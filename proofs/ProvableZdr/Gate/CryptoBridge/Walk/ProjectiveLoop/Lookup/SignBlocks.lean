import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Lookup.Finishing Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private theorem frame10482d : StackBlock table 360 496 3 0x10482d 0x104837 := by
  stack_load ⟨0x10482d,4,.sib 4 none 0 (.d8 12),32,0⟩ at 12
  stack_reg 0x104834
  stack_reg 0x104837
  exact .stop

private theorem frame10483c : StackBlock table 360 496 1 0x10483c 0x10483e := by
  stack_reg 0x10483e
  exact .stop

private theorem frame10483e : StackBlock table 360 496 8 0x10483e 0x10486c := by
  stack_load ⟨0x10483e,5,.sib 4 none 0 (.d8 72),64,0⟩ at 72
  stack_store ⟨0x104843, 8, (.sib 4 none 0 (.d32 0x88)), 64, .move (.reg 0)⟩ at 136
  stack_load ⟨0x10484b,5,.sib 4 none 0 (.d8 64),64,0⟩ at 64
  stack_store ⟨0x104850, 8, (.sib 4 none 0 (.d32 0x80)), 64, .move (.reg 0)⟩ at 128
  stack_load ⟨0x104858,5,.sib 4 none 0 (.d8 48),64,0⟩ at 48
  stack_load ⟨0x10485d,5,.sib 4 none 0 (.d8 56),64,1⟩ at 56
  stack_store ⟨0x104862, 5, (.sib 4 none 0 (.d8 0x78)), 64, .move (.reg 1)⟩ at 120
  stack_store ⟨0x104867, 5, (.sib 4 none 0 (.d8 0x70)), 64, .move (.reg 0)⟩ at 112
  exact .stop

private theorem frame10486c : StackBlock table 360 496 3 0x10486c 0x10487c := by
  stack_reg 0x104874
  stack_reg 0x104879
  stack_reg 0x10487c
  exact .stop

private theorem frame104881 : StackBlock table 360 496 1 0x104881 0x104889 := by
  stack_reg 0x104889
  exact .stop

private theorem frame104889 : StackBlock table 360 496 8 0x104889 0x1048bd := by
  stack_load ⟨0x104889,5,.sib 4 none 0 (.d8 80),64,0⟩ at 80
  stack_store ⟨0x10488e, 8, (.sib 4 none 0 (.d32 0x118)), 64, .move (.reg 0)⟩ at 280
  stack_load ⟨0x104896,5,.sib 4 none 0 (.d8 88),64,0⟩ at 88
  stack_store ⟨0x10489b, 8, (.sib 4 none 0 (.d32 0x120)), 64, .move (.reg 0)⟩ at 288
  stack_load ⟨0x1048a3,5,.sib 4 none 0 (.d8 96),64,0⟩ at 96
  stack_store ⟨0x1048a8, 8, (.sib 4 none 0 (.d32 0x128)), 64, .move (.reg 0)⟩ at 296
  stack_load ⟨0x1048b0,5,.sib 4 none 0 (.d8 104),64,0⟩ at 104
  stack_store ⟨0x1048b5, 8, (.sib 4 none 0 (.d32 0x130)), 64, .move (.reg 0)⟩ at 304
  exact .stop

private theorem frame1048bd : StackBlock table 360 496 8 0x1048bd 0x1048f1 := by
  stack_load ⟨0x1048bd,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  stack_load ⟨0x1048c2,5,.sib 4 none 0 (.d8 24),64,1⟩ at 24
  stack_store ⟨0x1048c7, 8, (.sib 4 none 0 (.d32 0xd8)), 64, .move (.reg 0)⟩ at 216
  stack_store ⟨0x1048cf, 8, (.sib 4 none 0 (.d32 0xe0)), 64, .move (.reg 1)⟩ at 224
  stack_load ⟨0x1048d7,5,.sib 4 none 0 (.d8 32),64,0⟩ at 32
  stack_store ⟨0x1048dc, 8, (.sib 4 none 0 (.d32 0xe8)), 64, .move (.reg 0)⟩ at 232
  stack_load ⟨0x1048e4,5,.sib 4 none 0 (.d8 40),64,0⟩ at 40
  stack_store ⟨0x1048e9, 8, (.sib 4 none 0 (.d32 0xf0)), 64, .move (.reg 0)⟩ at 240
  exact .stop

private theorem frame1048f1 : StackBlock table 360 496 6 0x1048f1 0x10490a := by
  stack_reg 0x1048f5
  stack_reg 0x1048fa
  stack_reg 0x104902
  stack_reg 0x104905
  stack_reg 0x104908
  stack_reg 0x10490a
  exact .stop

private theorem frame10490f : StackBlock table 360 496 4 0x10490f 0x104921 := by
  stack_reg 0x104917
  stack_reg 0x10491c
  stack_reg 0x10491f
  stack_reg 0x104921
  exact .stop

private theorem frame104926 : StackBlock table 360 496 4 0x104926 0x104938 := by
  stack_reg 0x10492e
  stack_reg 0x104933
  stack_reg 0x104936
  stack_reg 0x104938
  exact .stop

private theorem frame10493d : StackBlock table 360 496 3 0x10493d 0x104948 := by
  stack_reg 0x104942
  stack_reg 0x104945
  stack_reg 0x104948
  exact .stop

private theorem frame10494b : StackBlock table 360 496 3 0x10494b 0x10495b := by
  stack_reg 0x104950
  stack_load ⟨0x104950,8,.sib 4 none 0 (.d32 208),64,7⟩ at 208
  stack_reg 0x10495b
  exact .stop

theorem signBlock {off count stop} (mem : (off,count,stop) ∈ signSpans) :
    StackBlock table 360 496 count (Extracted.textAddress+BitVec.ofNat 64 off) (Extracted.textAddress+BitVec.ofNat 64 stop) := by
  simp only [signSpans,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact frame10482d
  · exact frame10483c
  · exact frame10483e
  · exact frame10486c
  · exact frame104881
  · exact frame104889
  · exact frame1048bd
  · exact frame1048f1
  · exact frame10490f
  · exact frame104926
  · exact frame10493d
  · exact frame10494b

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
