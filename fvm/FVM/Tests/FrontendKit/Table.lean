import FVM.Libraries.FrontendKit.Table

/-!
# Tests of `FVM.Libraries.FrontendKit.Table`

Codes computed by compiled code and in the kernel; coded lookups and Boolean checks on two public
tables, the RISC-V integer registers by ABI name and the chemical elements by name; and a made-up
checker of a program's labels in the module's pattern: a `Bool` function on coded data, its
soundness proved once, and each program's fact by `decide +kernel`.

*Timings* (Lean v4.35.0 on a Linux virtual machine of 8 vCPUs: `lake lean` on a file
importing this one, with `Elab.async` off and the profiler on; the kernel's "type checking" time of
each declaration, six runs in two orders, medians; the first declaration of a run, slowed by
warm-up, left out). The baselines, each statement proved by `decide +kernel` on it directly, were
timed in a scratch file, not kept. On `elements`:

| statement | by `decide +kernel` on the statement | through this module |
|---|---|---|
| the names are distinct (6,903 pairs) | 5.1 s | 0.37 s, `nodupB` (14x) |
| `elements.lookup "oganesson"`, the last entry | 150 ms | 5 ms on `elementsCoded` (30x) |
| `elementsCoded_eq`, once per table | | 0.2 s |
| `"oganesson"` among the names, or looked up through `ofList` | 110-150 ms | 140-200 ms |

The gain comes only where a string would be compared many times, such as pairs of keys, coded once,
or lookups in a coded literal, coded never. One lookup through `CodedTable.ofList`, or one
membership test on keys coded in the kernel, codes every key it passes, which costs as much as
comparing them as strings, or more.
-/

open FVM.FrontendKit

namespace FVM.Tests.FrontendKit.Table

/-! ## Codes -/

#guard stringCode "" == 0
#guard stringCode "a" == 98
#guard stringCode "ab" == 98 + 257 * 99
-- `é` is the two bytes `0xC3 0xA9`.
#guard stringCode "é" == 196 + 257 * 170
-- A string and its extension by a zero byte differ: no digit is `0`.
#guard stringCode "a\x00" == 98 + 257 * 1
-- The kernel computes the same codes from the literals.
example : stringCode "ab" = 25541 := by decide +kernel
example : stringCode "é" = 43886 := by decide +kernel

/-! ## The RISC-V integer registers -/

/-- The RISC-V integer registers by ABI name, from the calling-convention table of the RISC-V
unprivileged ISA; `fp` is another name of `s0`. -/
def abiRegisters : List (String × Nat) :=
  [("zero", 0), ("ra", 1), ("sp", 2), ("gp", 3), ("tp", 4), ("t0", 5), ("t1", 6), ("t2", 7),
   ("s0", 8), ("fp", 8), ("s1", 9), ("a0", 10), ("a1", 11), ("a2", 12), ("a3", 13), ("a4", 14),
   ("a5", 15), ("a6", 16), ("a7", 17), ("s2", 18), ("s3", 19), ("s4", 20), ("s5", 21), ("s6", 22),
   ("s7", 23), ("s8", 24), ("s9", 25), ("s10", 26), ("s11", 27), ("t3", 28), ("t4", 29), ("t5", 30),
   ("t6", 31)]

/-- `abiRegisters` with its keys coded, as a front end prints it. -/
def abiCoded : CodedTable Nat :=
  [(1908776388, 0), (25301, 1), (29157, 2), (29145, 3), (29158, 4), (12710, 5), (12967, 6),
   (13224, 7), (12709, 8), (29144, 8), (12966, 9), (12691, 10), (12948, 11), (13205, 12),
   (13462, 13), (13719, 14), (13976, 15), (14233, 16), (14490, 17), (13223, 18), (13480, 19),
   (13737, 20), (13994, 21), (14251, 22), (14508, 23), (14765, 24), (15022, 25), (3249367, 26),
   (3315416, 27), (13481, 28), (13738, 29), (13995, 30), (14252, 31)]

/-- The coded literal is the coded table, checked once. -/
theorem abiCoded_eq : CodedTable.ofList abiRegisters = abiCoded := by decide +kernel

#guard (CodedTable.ofList abiRegisters).lookup (stringCode "a0") == some 10
#guard (CodedTable.ofList abiRegisters).lookup (stringCode "x0") == none
#guard abiCoded.lookup (stringCode "s11") == abiRegisters.lookup "s11"

-- Lookups on the coded literal, `fp` and `s0` being one register.
example : abiRegisters.lookup "fp" = some 8 := by
  rw [← CodedTable.lookup_ofList, abiCoded_eq]; decide +kernel
example : abiRegisters.lookup "t6" = some 31 := by
  rw [← CodedTable.lookup_ofList, abiCoded_eq]; decide +kernel
example : abiRegisters.lookup "x31" = none := by
  rw [← CodedTable.lookup_ofList, abiCoded_eq]; decide +kernel

-- A search by key on the entries, as a coded lookup.
example : (abiRegisters.find? fun e => e.1 == "sp").map (·.2) = some 2 :=
  (CodedTable.find?_eq_lookup Prod.fst Prod.snd "sp" abiRegisters).trans (by decide +kernel)

-- The names are distinct; the numbers are not.
example : (abiRegisters.map (·.1)).Nodup := nodupB_map_stringCode_iff.1 (by decide +kernel)
example : ¬ (abiRegisters.map (·.2)).Nodup := by rw [← nodupB_iff]; decide +kernel
example : "gp" ∈ abiRegisters.map (·.1) := memB_map_stringCode_iff.1 (by decide +kernel)
example : "x0" ∉ abiRegisters.map (·.1) := by rw [← memB_map_stringCode_iff]; decide +kernel

/-! ## The chemical elements -/

/-- The chemical elements by English name, with their atomic numbers (IUPAC). -/
def elements : List (String × Nat) :=
  [("hydrogen", 1), ("helium", 2), ("lithium", 3), ("beryllium", 4), ("boron", 5), ("carbon", 6),
   ("nitrogen", 7), ("oxygen", 8), ("fluorine", 9), ("neon", 10), ("sodium", 11), ("magnesium", 12),
   ("aluminium", 13), ("silicon", 14), ("phosphorus", 15), ("sulfur", 16), ("chlorine", 17),
   ("argon", 18), ("potassium", 19), ("calcium", 20), ("scandium", 21), ("titanium", 22),
   ("vanadium", 23), ("chromium", 24), ("manganese", 25), ("iron", 26), ("cobalt", 27),
   ("nickel", 28), ("copper", 29), ("zinc", 30), ("gallium", 31), ("germanium", 32),
   ("arsenic", 33), ("selenium", 34), ("bromine", 35), ("krypton", 36), ("rubidium", 37),
   ("strontium", 38), ("yttrium", 39), ("zirconium", 40), ("niobium", 41), ("molybdenum", 42),
   ("technetium", 43), ("ruthenium", 44), ("rhodium", 45), ("palladium", 46), ("silver", 47),
   ("cadmium", 48), ("indium", 49), ("tin", 50), ("antimony", 51), ("tellurium", 52),
   ("iodine", 53), ("xenon", 54), ("caesium", 55), ("barium", 56), ("lanthanum", 57),
   ("cerium", 58), ("praseodymium", 59), ("neodymium", 60), ("promethium", 61), ("samarium", 62),
   ("europium", 63), ("gadolinium", 64), ("terbium", 65), ("dysprosium", 66), ("holmium", 67),
   ("erbium", 68), ("thulium", 69), ("ytterbium", 70), ("lutetium", 71), ("hafnium", 72),
   ("tantalum", 73), ("tungsten", 74), ("rhenium", 75), ("osmium", 76), ("iridium", 77),
   ("platinum", 78), ("gold", 79), ("mercury", 80), ("thallium", 81), ("lead", 82), ("bismuth", 83),
   ("polonium", 84), ("astatine", 85), ("radon", 86), ("francium", 87), ("radium", 88),
   ("actinium", 89), ("thorium", 90), ("protactinium", 91), ("uranium", 92), ("neptunium", 93),
   ("plutonium", 94), ("americium", 95), ("curium", 96), ("berkelium", 97), ("californium", 98),
   ("einsteinium", 99), ("fermium", 100), ("mendelevium", 101), ("nobelium", 102),
   ("lawrencium", 103), ("rutherfordium", 104), ("dubnium", 105), ("seaborgium", 106),
   ("bohrium", 107), ("hassium", 108), ("meitnerium", 109), ("darmstadtium", 110),
   ("roentgenium", 111), ("copernicium", 112), ("nihonium", 113), ("flerovium", 114),
   ("moscovium", 115), ("livermorium", 116), ("tennessine", 117), ("oganesson", 118)]

/-- `elements` with its keys coded, as a front end prints it. -/
def elementsCoded : CodedTable Nat :=
  [(8249185753029858664, 1), (123843616276106, 2), (31827809316051971, 3),
   (2102194981965908457694, 4), (486142993445, 5), (124938477919867, 6), (8249185753030911342, 7),
   (124894938557088, 8), (7585320803861196396, 9), (1891603636, 10), (123843615750295, 11),
   (2102194989783267968207, 12), (2102194984194927337434, 13), (32109193035833080, 14),
   (569610807900945713136485, 15), (129449339821735, 16), (7585320803860600924, 17),
   (486142267676, 18), (2102194989844122746350, 19), (31827809230648549, 20),
   (8179746976673096796, 21), (8179747020078387571, 22), (8179746976453285213, 23),
   (8179747015953429100, 24), (1949796545296823348920, 25), (1891606972, 26), (131652301839227, 27),
   (122652695212412, 28), (129379710303887, 29), (1704818104, 30), (31827809383419890, 31),
   (2102194984160027374286, 32), (28933009143543276, 33), (8179747020145756522, 34),
   (29514866856220403, 35), (32109267317512990, 36), (8179746976588294505, 37),
   (2102194990943702800894, 38), (31827809485800741, 39), (2102194984220932215017, 40),
   (31827809213874170, 41), (540264478595009021951046, 42), (540264112662436692449600, 43),
   (2102194984177392519146, 44), (31827809247823103, 45), (2102194972948461071810, 46),
   (129379811885723, 47), (31827809399866087, 48), (123843615750028, 49), (7358798, 50),
   (9066350699506725495, 51), (2102194988731878983660, 52), (114843839313022, 53),
   (486142726701, 54), (31827809501779694, 55), (123843616671366, 56), (2102196410299707192529, 57),
   (123843616672395, 58), (35683904245501394781996815403, 59), (2102194983143418801376, 60),
   (540264109221573149092948, 61), (8179747037527804775, 62), (8179747029040843646, 63),
   (540264110938091860874291, 64), (31827809214071295, 65), (540264112385529020604777, 66),
   (31827809400398082, 67), (123843615618954, 68), (31827809384016143, 69),
   (2102194970780194993646, 70), (8179747046321111425, 71), (31827809416972783, 72),
   (8179750327153070446, 73), (8249200345307288960, 74), (31827809416908543, 75),
   (123843616345760, 76), (31827809247429370, 77), (8179752604361763954, 78), (1721662122, 79),
   (35282139806199310, 80), (8179747011538912104, 81), (1720933018, 82), (30386056558032387, 83),
   (8179747020315505019, 84), (7585320812348428641, 85), (486142065177, 86),
   (8179746972310630237, 87), (123843615746696, 88), (8179747020214182754, 89),
   (31827809485467407, 90), (35683904263352320946723118891, 91), (31827809416646920, 92),
   (2102194984247395472366, 93), (2102194984221220982006, 94), (2102194971862307330245, 95),
   (123843616676507, 96), (2102194981935133520585, 97), (138847876513686163800377252, 98),
   (138847876511081782228271541, 99), (31827809400791804, 100), (138847877102346293642958758, 101),
   (8179747011420157795, 102), (540264107774162267553345, 103),
   (9170763346942407083936264778909, 104), (31827809416713723, 105),
   (540264108931237468846648, 106), (31827809485006845, 107), (31827809502704385, 108),
   (540264112086163281509705, 109), (35683904377163497685368338203, 110),
   (138847876509931477222529208, 111), (138847875696529108813117865, 112),
   (8179747020315239279, 113), (2102194993190425120482, 114), (2102194993190171427051, 115),
   (138847876809024201476540358, 116), (501002854066779822824774, 117),
   (2120784712193754699990, 118)]

/-- The coded literal is the coded table, checked once. -/
theorem elementsCoded_eq : CodedTable.ofList elements = elementsCoded := by decide +kernel

example : (elements.map (·.1)).Nodup := nodupB_map_stringCode_iff.1 (by decide +kernel)
example : elements.lookup "oganesson" = some 118 := by
  rw [← CodedTable.lookup_ofList, elementsCoded_eq]; decide +kernel
example : "tennessine" ∈ elements.map (·.1) := memB_map_stringCode_iff.1 (by decide +kernel)

/-! ## A checker in the module's pattern -/

/-- A block of a made-up language: its label and the labels it jumps to. -/
abbrev Block := String × List String

/-- What a proof file needs of a program's labels: no label is declared twice, and every jump goes
to a declared label. -/
def LabelsOk (p : List Block) : Prop :=
  (p.map (·.1)).Nodup ∧ ∀ b ∈ p, ∀ t ∈ b.2, t ∈ p.map (·.1)

/-- A block with its labels coded. -/
def codeBlock (b : Block) : Nat × List Nat := (stringCode b.1, b.2.map stringCode)

/-- The checker, on coded blocks. -/
def labelsOkB (c : List (Nat × List Nat)) : Bool :=
  nodupB (c.map (·.1)) && c.all fun b => b.2.all fun t => memB t (c.map (·.1))

/-- The checker decides `LabelsOk`, proved once from the module's lemmas. -/
theorem labelsOkB_iff (p : List Block) : labelsOkB (p.map codeBlock) = true ↔ LabelsOk p := by
  have hk : (p.map codeBlock).map (·.1) = (p.map (·.1)).map stringCode := by
    simp [codeBlock]
  simp only [labelsOkB, hk, Bool.and_eq_true, nodupB_map_stringCode_iff, List.all_eq_true,
    List.forall_mem_map, codeBlock, memB_map_stringCode_iff, LabelsOk]

/-- A made-up program with a loop and an exit. -/
def loopProg : List Block :=
  [("entry", ["head"]), ("head", ["body", "exit"]), ("body", ["head", "fail"]),
   ("fail", ["exit"]), ("exit", [])]

example : LabelsOk loopProg := (labelsOkB_iff loopProg).1 (by decide +kernel)
-- A jump to an undeclared label, and a label declared twice, are rejected.
#guard !labelsOkB ((("stray", ["nowhere"]) :: loopProg).map codeBlock)
#guard !labelsOkB ((("exit", []) :: loopProg).map codeBlock)
example : ¬ LabelsOk (("exit", []) :: loopProg) := by
  rw [← labelsOkB_iff]; decide +kernel

end FVM.Tests.FrontendKit.Table
