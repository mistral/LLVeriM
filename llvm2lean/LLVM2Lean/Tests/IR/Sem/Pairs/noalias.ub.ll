; noalias (LangRef "Parameter Attributes"): a byte modified through %p and read through %q, which
; aliases it. Checked under SemCfg.noaliasExact, on by default; under SemCfg.relaxed noalias is a
; caller assumption.
define i32 @na(ptr noalias %p, ptr %q) {
  store i32 1, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  %v = call i32 @na(ptr %a, ptr %a)
  ret i32 %v
}
