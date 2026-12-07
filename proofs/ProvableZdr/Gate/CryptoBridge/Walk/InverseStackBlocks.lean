import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import P256.Proofs.Field.Inverse.State

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse Sec1
open scoped Sec1.StackBlock
attribute [local instance] bodyBindings

theorem candidateAndFlag : StackBlock table 168 880 9 0x11411e 0x11414f := by
  stack_load ⟨0x11411e,5,.sib 4 none 0 (.d8 24),64,0⟩ at 24
  stack_store ⟨0x114123,8,.sib 4 none 0 (.d32 136),64,.move (.reg 0)⟩ at 136
  stack_load ⟨0x11412b,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  stack_store ⟨0x114130,8,.sib 4 none 0 (.d32 128),64,.move (.reg 0)⟩ at 128
  stack_load ⟨0x114138,4,.sib 4 none 0 .none,64,0⟩ at 0
  stack_load ⟨0x11413c,5,.sib 4 none 0 (.d8 8),64,1⟩ at 8
  stack_store ⟨0x114141,5,.sib 4 none 0 (.d8 120),64,.move (.reg 1)⟩ at 120
  stack_store ⟨0x114146,5,.sib 4 none 0 (.d8 112),64,.move (.reg 0)⟩ at 112
  stack_load ⟨0x11414b,4,.sib 4 none 0 (.d8 32),32,7⟩ at 32
  exact .stop

theorem firstArguments : StackBlock table 168 880 11 0x114154 0x114196 := by
  stack_store ⟨0x114154,7,.sib 4 none 0 (.d32 144),8,.move (.reg 0)⟩ at 144
  stack_store ⟨0x11415b,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩ at 24
  stack_store ⟨0x114164,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩ at 16
  stack_store ⟨0x11416d,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩ at 8
  stack_store ⟨0x114176,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩ at 0
  stack_reg 0x114181
  stack_reg 0x114184
  stack_reg 0x114189
  stack_reg 0x11418e
  stack_reg 0x114193
  stack_reg 0x114196
  exact .stop

theorem secondArguments : StackBlock table 168 880 18 0x11419b 0x1141ff := by
  stack_load ⟨0x11419b,5,.sib 4 none 0 (.d8 24),64,0⟩ at 24
  stack_store ⟨0x1141a0,5,.sib 4 none 0 (.d8 64),64,.move (.reg 0)⟩ at 64
  stack_load ⟨0x1141a5,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  stack_store ⟨0x1141aa,5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩ at 56
  stack_load ⟨0x1141af,4,.sib 4 none 0 .none,64,0⟩ at 0
  stack_load ⟨0x1141b3,5,.sib 4 none 0 (.d8 8),64,1⟩ at 8
  stack_store ⟨0x1141b8,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩ at 48
  stack_store ⟨0x1141bd,5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_store ⟨0x1141c2,5,.sib 4 none 0 (.d8 72),8,.move (.reg 5)⟩ at 72
  stack_store ⟨0x1141c7,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩ at 24
  stack_store ⟨0x1141d0,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩ at 16
  stack_store ⟨0x1141d9,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩ at 8
  stack_store ⟨0x1141e2,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩ at 0
  stack_reg 0x1141ed
  stack_reg 0x1141f2
  stack_reg 0x1141f7
  stack_reg 0x1141fc
  stack_reg 0x1141ff
  exact .stop

theorem stackBlock {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first j s t pc stop count}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (path : Advances (returnBoundary initial) j initial t) (pre : Pre s (returnBoundary initial))
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (frame : FrameState s t) (rows : StackBlock table 168 880 count pc stop)
    (base : P256At image v j pc (fun _ => False)) :
    P256At image v (j+count) stop (fun _ => False) := by
  exact (StackBlock.runWithin (p256Key image) v rc ep call machine valid fp src entered pre.stack stack
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => StackBlock tbl 168 880 count pc stop) rows) past
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans path); exact frame.rsp⟩).atPC

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
