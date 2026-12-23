; rule 6 fixture (RetF6's decl link at malloc/free), also
; (StrAccEnvAt at a reached free frame): an argc @main that calls the declared
; @malloc(i64 16), stores %argc through it, frees it and returns %argc. (Not malloc0_free.ll:
; free(malloc(0)) is D-0004, UB in Vellvm.) The store carries `align 4`: without it the store fails
; FragmentX.accessAnnOk (D-0003) and the program is not InF6. In F6 and in CorrP: inF6_PMF, corrP_PMF
; (ArgvStrAccEnvExamples).
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 16)
  store i32 %argc, ptr %p, align 4
  call void @free(ptr %p)
  ret i32 %argc
}
