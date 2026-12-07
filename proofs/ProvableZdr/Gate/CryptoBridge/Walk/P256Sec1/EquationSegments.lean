import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.EquationWalk

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

open scoped StackBlock

theorem copyYRows : StackBlock table 760 3360 8 0x1109fa 0x110a2e := by
  stack_load ⟨0x1109fa,8,.sib 4 none 0 (.d32 472),64,0⟩ at 472
  stack_store ⟨0x110a02,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_load ⟨0x110a07,8,.sib 4 none 0 (.d32 464),64,0⟩ at 464
  stack_store ⟨0x110a0f,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ at 32
  stack_load ⟨0x110a14,8,.sib 4 none 0 (.d32 448),64,0⟩ at 448
  stack_load ⟨0x110a1c,8,.sib 4 none 0 (.d32 456),64,1⟩ at 456
  stack_store ⟨0x110a24,5,.sib 4 none 0 (.d8 24),64,.move (.reg 1)⟩ at 24
  stack_store ⟨0x110a29,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  exact .stop

theorem squareYArgsRows : StackBlock table 760 3360 4 0x110a2e 0x110a41 := by
  stack_reg 0x110a36
  stack_reg 0x110a3b
  stack_reg 0x110a3e
  stack_reg 0x110a41
  exact .stop

theorem copyXRows : StackBlock table 760 3360 8 0x110a46 0x110a7a := by
  stack_load ⟨0x110a46,8,.sib 4 none 0 (.d32 504),64,0⟩ at 504
  stack_store ⟨0x110a4e,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_load ⟨0x110a53,8,.sib 4 none 0 (.d32 496),64,0⟩ at 496
  stack_store ⟨0x110a5b,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ at 32
  stack_load ⟨0x110a60,8,.sib 4 none 0 (.d32 480),64,0⟩ at 480
  stack_load ⟨0x110a68,8,.sib 4 none 0 (.d32 488),64,1⟩ at 488
  stack_store ⟨0x110a70,5,.sib 4 none 0 (.d8 24),64,.move (.reg 1)⟩ at 24
  stack_store ⟨0x110a75,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  exact .stop

theorem squareXArgsRows : StackBlock table 760 3360 4 0x110a7a 0x110a8d := by
  stack_reg 0x110a82
  stack_reg 0x110a87
  stack_reg 0x110a8a
  stack_reg 0x110a8d
  exact .stop

theorem cubeXArgsRows : StackBlock table 760 3360 4 0x110a92 0x110aa3 := by
  stack_reg 0x110a9a
  stack_reg 0x110a9d
  stack_reg 0x110aa0
  stack_reg 0x110aa3
  exact .stop

theorem storeARows : StackBlock table 760 3360 6 0x110aa8 0x110ad8 := by
  stack_reg 0x110ab2
  stack_store ⟨0x110ab2,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_reg 0x110ac1
  stack_store ⟨0x110ac1,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ at 24
  stack_store ⟨0x110ac6,9,.sib 4 none 0 (.d8 32),64,.move (.imm 0)⟩ at 32
  stack_store ⟨0x110acf,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0xfffffffffffffffc)⟩ at 16
  exact .stop

theorem linearArgsRows : StackBlock table 760 3360 4 0x110ad8 0x110aeb := by
  stack_reg 0x110ae0
  stack_reg 0x110ae5
  stack_reg 0x110ae8
  stack_reg 0x110aeb
  exact .stop

theorem addLinearArgsRows : StackBlock table 760 3360 4 0x110af0 0x110b01 := by
  stack_reg 0x110af8
  stack_reg 0x110afb
  stack_reg 0x110afe
  stack_reg 0x110b01
  exact .stop

theorem storeBRows : StackBlock table 760 3360 8 0x110b06 0x110b42 := by
  stack_reg 0x110b10
  stack_store ⟨0x110b10,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_reg 0x110b1f
  stack_store ⟨0x110b1f,5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ at 32
  stack_reg 0x110b2e
  stack_store ⟨0x110b2e,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ at 24
  stack_reg 0x110b3d
  stack_store ⟨0x110b3d,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  exact .stop

theorem addConstantArgsRows : StackBlock table 760 3360 4 0x110b42 0x110b55 := by
  stack_reg 0x110b4a
  stack_reg 0x110b4f
  stack_reg 0x110b52
  stack_reg 0x110b55
  exact .stop

theorem outputXRows : StackBlock table 760 3360 8 0x110b5a 0x110b9a := by
  stack_load ⟨0x110b5a,8,.sib 4 none 0 (.d32 480),64,0⟩ at 480
  stack_load ⟨0x110b62,8,.sib 4 none 0 (.d32 488),64,1⟩ at 488
  stack_store ⟨0x110b6a,8,.sib 4 none 0 (.d32 512),64,.move (.reg 0)⟩ at 512
  stack_store ⟨0x110b72,8,.sib 4 none 0 (.d32 520),64,.move (.reg 1)⟩ at 520
  stack_load ⟨0x110b7a,8,.sib 4 none 0 (.d32 496),64,0⟩ at 496
  stack_store ⟨0x110b82,8,.sib 4 none 0 (.d32 528),64,.move (.reg 0)⟩ at 528
  stack_load ⟨0x110b8a,8,.sib 4 none 0 (.d32 504),64,0⟩ at 504
  stack_store ⟨0x110b92,8,.sib 4 none 0 (.d32 536),64,.move (.reg 0)⟩ at 536
  exact .stop

theorem outputYRows : StackBlock table 760 3360 8 0x110b9a 0x110bda := by
  stack_load ⟨0x110b9a,8,.sib 4 none 0 (.d32 448),64,0⟩ at 448
  stack_load ⟨0x110ba2,8,.sib 4 none 0 (.d32 456),64,1⟩ at 456
  stack_store ⟨0x110baa,8,.sib 4 none 0 (.d32 544),64,.move (.reg 0)⟩ at 544
  stack_store ⟨0x110bb2,8,.sib 4 none 0 (.d32 552),64,.move (.reg 1)⟩ at 552
  stack_load ⟨0x110bba,8,.sib 4 none 0 (.d32 464),64,0⟩ at 464
  stack_store ⟨0x110bc2,8,.sib 4 none 0 (.d32 560),64,.move (.reg 0)⟩ at 560
  stack_load ⟨0x110bca,8,.sib 4 none 0 (.d32 472),64,0⟩ at 472
  stack_store ⟨0x110bd2,8,.sib 4 none 0 (.d32 568),64,.move (.reg 0)⟩ at 568
  exact .stop

theorem compareArgsRows : StackBlock table 760 3360 2 0x110bda 0x110be0 := by
  stack_reg 0x110bdd
  stack_reg 0x110be0
  exact .stop

theorem equationSegmentRows {pc n stop}
    (part : P256.Proofs.Sec1.Affine.Uncompressed.Curve.Segment pc n stop) : StackBlock table 760 3360 n pc stop := by
  cases part with
  | copyY => exact copyYRows
  | squareYArgs => exact squareYArgsRows
  | copyX => exact copyXRows
  | squareXArgs => exact squareXArgsRows
  | cubeXArgs => exact cubeXArgsRows
  | storeA => exact storeARows
  | linearArgs => exact linearArgsRows
  | addLinearArgs => exact addLinearArgsRows
  | storeB => exact storeBRows
  | addConstantArgs => exact addConstantArgsRows
  | outputX => exact outputXRows
  | outputY => exact outputYRows
  | compareArgs => exact compareArgsRows

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
