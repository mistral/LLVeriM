import FVM.Validations.OS.Native

/-!
# Validation of `OS`

The library's numbers, layouts and kernel readings against a running kernel, Linux 6.18.63 near
the pinned v6.18.66, case by case, an experiment whose results are recorded:
* `Recorded`, the output of the native probe `scripts/probe.c`, which calls each modelled system
  call of x86-64 Linux and prints what the kernel answers;
* `Native`, which checks that output against the library: the system-call and error numbers, the
  layouts of the records the kernel writes, `MAX_RW_COUNT`, and each case against the kernel
  reading it backs.

The readings themselves follow the kernel's source at a pinned tag. `scripts/recheck.py` compares
the library's constants with the kernel's headers at a tag, and checks that each reading's cited
code still holds its anchor line, so that a new tag is read again where it changed. Its docstring,
and `scripts/run-probe.sh`'s header, say how to rerun each. A build checks the recorded output and
runs neither script. Everything is in the namespace `FVM.Validations.OS` (docs: operating system,
"Kernel readings").
-/
