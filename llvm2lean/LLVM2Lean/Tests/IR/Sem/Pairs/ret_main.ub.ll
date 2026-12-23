; The entry function's own return attributes (LangRef "Parameter Attributes", noundef and range):
; 7 is outside [0, 4), so poison, which noundef makes UB. llubi never applies them (it checks a
; callee's return attributes in its caller, and @main has none) and exits 7. Finding F2;
; allowlist rule 5.
define noundef range(i32 0, 4) i32 @main() {
  ret i32 7
}
