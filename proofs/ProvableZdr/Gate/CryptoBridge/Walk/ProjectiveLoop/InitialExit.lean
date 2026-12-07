import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Counter
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply.Machine.Loop Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private theorem increment : StackBlock table 376 1400 2 0x103302 0x10330d := by
  stack_reg 0x103306
  stack_reg 0x10330d
  exact .stop

private theorem install : StackBlock table 376 1400 7 0x103313 0x103340 := by
  stack_reg 0x103317
  stack_reg 0x10331d
  stack_reg 0x103322
  stack_reg 0x10332a
  stack_store ⟨0x10332a,5,.sib 4 none 0 (.d8 24),64,.move (.reg 3)⟩ at 24
  stack_load ⟨0x10332f,4,.sib 4 none 0 .none,64,14⟩ at 0
  stack_reg 0x103340
  exact .stop

theorem initialExit {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t u} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (pre : Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (past : start ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x103302 (fun _ => False)) (frame : FrameState s t 96 1400 376)
    (branch : Advances (returnBoundary initial) 4 t u) (fu : FrameState s u 96 1400 376) (ip : u.RIP = 0x103313) :
    P256At image v (tick+11) 0x103340 (fun _ => False) := by
  let key := p256Key image
  have p2 := StackBlock.runWithin key v rc ep call machine valid fp cursor entry pre.stack inside
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => StackBlock tbl 376 1400 2 0x103302 0x10330d) increment) past
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans path); exact frame.rsp⟩
  have p3 := compareCounter image v rc ep call machine valid fp cursor entry pre inside (by omega) p2
  have p4 := p3.guardTo key v rc ep call machine valid fp cursor (op := .branch (.conditional 5) 2 (-99))
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,path.trans branch,ip⟩
  exact frameBlock (tick := tick+4) (len := 7) image v rc ep call machine valid fp cursor entry pre inside (by omega)
    (path.trans branch) fu install p4

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
