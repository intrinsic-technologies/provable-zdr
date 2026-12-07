import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Loop.Round Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private theorem frame103340 : StackBlock table 376 1400 3 0x103340 0x10334b := by
  stack_store ⟨0x103340, 5, (.sib 4 none 0 (.d8 0x8)), 64, .move (.reg 9)⟩ at 8
  stack_reg 0x103348
  stack_reg 0x10334b
  exact .stop

private theorem frame103350 : StackBlock table 376 1400 1 0x103350 0x103353 := by
  stack_reg 0x103353
  exact .stop

private theorem frame103358 : StackBlock table 376 1400 1 0x103358 0x10335b := by
  stack_reg 0x10335b
  exact .stop

private theorem frame103360 : StackBlock table 376 1400 1 0x103360 0x103363 := by
  stack_reg 0x103363
  exact .stop

private theorem frame103368 : StackBlock table 376 1400 6 0x103368 0x103380 := by
  stack_reg 0x10336b
  stack_reg 0x10336e
  stack_store ⟨0x10336e, 5, (.sib 4 none 0 (.d8 0x20)), 64, .move (.reg 15)⟩ at 32
  stack_reg 0x103376
  stack_reg 0x103378
  stack_reg 0x103380
  exact .stop

private theorem frame103380 : StackBlock table 376 1400 3 0x103380 0x10338b := by
  stack_reg 0x103385
  stack_reg 0x103388
  stack_reg 0x10338b
  exact .stop

private theorem frame1033a2 : StackBlock table 376 1400 2 0x1033a2 0x1033a8 := by
  stack_reg 0x1033a5
  stack_reg 0x1033a8
  exact .stop

private theorem frame1033ad : StackBlock table 376 1400 4 0x1033ad 0x1033bb := by
  stack_reg 0x1033b0
  stack_reg 0x1033b5
  stack_reg 0x1033b8
  stack_reg 0x1033bb
  exact .stop

theorem regularBlock {off count stop} (mem : (off,count,stop) ∈ regularSpans) :
    StackBlock table 376 1400 count (BitVec.ofNat 64 off) (BitVec.ofNat 64 stop) := by
  simp only [regularSpans,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact frame103340
  · exact frame103350
  · exact frame103358
  · exact frame103360
  · exact frame103368
  · exact frame103380
  · exact frame1033a2
  · exact frame1033ad

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
