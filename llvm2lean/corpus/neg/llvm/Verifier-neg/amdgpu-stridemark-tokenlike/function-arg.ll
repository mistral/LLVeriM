define void @f(target("amdgpu.stridemark") %mark) {
  ret void
}
; CHECK-ARG: Function takes token but isn't an intrinsic

