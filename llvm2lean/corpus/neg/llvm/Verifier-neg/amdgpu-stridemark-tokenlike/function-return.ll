define target("amdgpu.stridemark") @f() {
  ret target("amdgpu.stridemark") poison
}
; CHECK-RETURN: Function returns a token but isn't an intrinsic
