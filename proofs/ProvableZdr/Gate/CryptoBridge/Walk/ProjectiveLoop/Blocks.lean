import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import P256.Proofs.Projective.Multiply.Machine.Loop.Interface

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply.Machine.Loop
open Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

/-- Run a measured block at a fixed stack depth. -/
theorem calleeBlock {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick start s t len pc stop live entryPC bytes output reserve depth} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (pre : CalleePre s (returnBoundary initial) entryPC bytes output reserve)
    (contained : ∀ a, (Stack.region s reserve).Contains a → p256Owned w e a)
    (fits : depth ≤ reserve) (small : depth < 2^64)
    (past : start ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (frame : FrameState s t output reserve (BitVec.ofNat 64 depth)) (block : StackBlock table depth reserve len pc stop)
    (base : P256At image v tick pc live) : P256At image v (tick+len) stop (fun _ => False) := by
  exact (StackBlock.runWithin (p256Key image) v rc ep call machine valid fp cursor entry pre.stack contained
    (pre.avoids _ (by simp)) fits small
    (forWrapper image (fun tbl => StackBlock tbl depth reserve len pc stop) block) past
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans path); exact frame.rsp⟩).atPC

/-- Run a measured block at the loop's fixed stack depth. -/
theorem frameBlock {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick start s t len pc stop live} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (pre : Pre s (returnBoundary initial))
    (contained : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (past : start ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (frame : FrameState s t 96 1400 376) (block : StackBlock table 376 1400 len pc stop)
    (base : P256At image v tick pc live) : P256At image v (tick+len) stop (fun _ => False) :=
  calleeBlock image v rc ep call machine valid fp cursor entry pre.toCalleePre contained
    (by decide) (by decide) past path frame block base

theorem setupBlock : StackBlock table 376 1400 6 0x103261 0x10327d := by
  stack_reg 0x103264
  stack_reg 0x103267
  stack_store ⟨0x103267,5,.sib 4 none 0 (.d8 16),64,.move (.reg 7)⟩ at 16
  stack_reg 0x103271
  stack_reg 0x103276
  stack_reg 0x10327d
  exact .stop

theorem counterBlock : StackBlock table 376 1400 11 0x103290 0x1032c5 := by
  stack_reg 0x103293
  stack_reg 0x103297
  stack_reg 0x10329a
  stack_store ⟨0x10329a,4,.sib 4 none 0 .none,64,.move (.reg 0)⟩ at 0
  stack_reg 0x1032a1
  stack_reg 0x1032a4
  stack_reg 0x1032b0
  stack_reg 0x1032b5
  stack_reg 0x1032bd
  stack_reg 0x1032c0
  stack_reg 0x1032c5
  exact .stop

theorem lookupArgs : RegisterEffect.Sequence table 4 0x1032ce (fun _ => False) 0x1032df (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
