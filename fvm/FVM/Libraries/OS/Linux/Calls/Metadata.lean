import FVM.Libraries.OS.Linux.Calls.ReadWrite

/-!
# `fstat` on a description, and the empty path of `newfstatat`

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The operation of `fstat` on the open file description a descriptor names, one kernel critical
section inside the descriptor's lookup and put (`Descriptor.sectionOf`); `fstat` takes no position
lock (`fdget_raw`) (docs: operating system, "Descriptors"). It follows `vfs_fstat` and
`cp_new_stat` of Linux v6.18.66 (`fs/stat.c:280-286, :474-511, :554-563`), as kernel reading K14
reads them:

* **The record**: the kernel writes the whole `stat` record, 144 bytes, its padding zeroed
  (`recordOf`). The metadata is the environment's answer (`Ask.stat`), but for the file's type,
  which the library knows of a regular file, a directory or a pipe, and puts in the type bits of
  `st_mode` (`kind`).
* **`newfstatat` with an empty path** is `fstat` on its directory argument, when the flags are
  `AT_EMPTY_PATH` alone and the path's first byte is `0` (`emptyPath`; `vfs_empty_path`,
  `include/linux/fs.h:4147-4162`): the kernel reads that byte before it looks the descriptor up,
  so the read is a section of its own. Another path is not modelled.
-/

namespace FVM.OS.Linux.Metadata

open X86_64 ReadWrite

variable {X P : Type}

/-- **The type bits the library knows** of what a description refers to: a regular file, a
directory, a pipe's end; `none` for an outside stream, whose type the environment answers. -/
def kind : Target → Option Nat
  | .file _ => some FileType.S_IFREG
  | .directory _ => some FileType.S_IFDIR
  | .pipeRead _ | .pipeWrite _ => some FileType.S_IFIFO
  | .stream _ => none

/-- **The `stat` record of metadata `st`**, 144 bytes in x86-64's order (`cp_new_stat`,
`fs/stat.c:474-511`): each field from `st`, the times split into seconds and nanoseconds, the
padding zero, and the type bits of `st_mode` replaced by `k` when it is known. -/
def recordOf (k : Option Nat) (st : FVM.OS.Stat) : List UInt8 :=
  X86_64.stat.encode fun
    | "st_dev" => st.dev
    | "st_ino" => st.ino
    | "st_nlink" => st.nlink
    | "st_mode" => match k with
      | some k => k + st.mode % 0o10000
      | none => st.mode
    | "st_uid" => st.uid
    | "st_gid" => st.gid
    | "st_rdev" => st.rdev
    | "st_size" => st.size
    | "st_blksize" => st.blksize
    | "st_blocks" => st.blocks
    | "st_atime" => st.atime / 10 ^ 9
    | "st_atime_nsec" => st.atime % 10 ^ 9
    | "st_mtime" => st.mtime / 10 ^ 9
    | "st_mtime_nsec" => st.mtime % 10 ^ 9
    | "st_ctime" => st.ctime / 10 ^ 9
    | "st_ctime_nsec" => st.ctime % 10 ^ 9
    | _ => 0

/-- **The `fstat` of description `d` into `buf`** (`newfstat`, `fs/stat.c:554-563`): the
environment's metadata, written to the caller as a `stat` record; a failure writes nothing. -/
def fstat (buf : P) (d : Nat) : Spec X Unit P (Option Result) where
  ask _ s _ := match s.descriptionAt d with
    | some e => .stat e.target
    | none => .none
  step _ ans _ s :=
    match s.descriptionAt d, ans with
    | none, _ => give s (fails ErrorNumber.EBADF)
    | some e, .stat st =>
      (s, { result := some (.value 0), copyOut := some (buf, recordOf (kind e.target) st) })
    | some _, .fail err => give s (some (.error err))
    | some _, _ => give s none

/-- **Whether the path at `path` is empty**: its first byte copied in, `true` when it is `0`
(`vfs_empty_path`, `include/linux/fs.h:4147-4162`). -/
def emptyPath (path : P) : Spec X Unit P Bool where
  copyIn _ _ _ := some (path, 1)
  step _ _ seen s := give s (seen.bytes == [0])

theorem fstat_puts (buf : P) (d : Nat) (ans : Answer) (seen : Seen) (s : State X) :
    ((fstat buf d).step () ans seen s).2.puts = [] := by
  simp only [fstat]
  repeat' split
  all_goals rfl

/-- **`fstat` touches no kernel location** of its own. -/
theorem fstat_touchesOk (buf : P) (d : Nat) : (fstat (X := X) buf d).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ ans seen s => fstat_puts buf d ans seen s)

/-- **Reading the path touches no kernel location.** -/
theorem emptyPath_touchesOk (path : P) : (emptyPath (X := X) path).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

end FVM.OS.Linux.Metadata
