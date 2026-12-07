import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.InitialExit

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine.Loop Round Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private theorem increment : StackBlock table 376 1400 2 0x1033be 0x1033c9 := by
  stack_reg 0x1033c2
  stack_reg 0x1033c9
  exact .stop

private theorem decrement : StackBlock table 376 1400 3 0x1033ce 0x1033db := by
  stack_load ⟨0x1033ce,5,.sib 4 none 0 (.d8 8),64,9⟩ at 8
  stack_reg 0x1033d6
  stack_load ⟨0x1033d6,5,.sib 4 none 0 (.d8 32),64,15⟩ at 32
  exact .stop

theorem skipTable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x1033be (fun _ => False)) {u}
    (branch : Advances (returnBoundary initial) 4 t u) (ip : u.RIP = 0x1033ce) :
    P256At image v (tick+4) 0x1033ce (fun _ => False) := by
  let key := p256Key image
  have p2 := frameBlock image v rc ep call machine valid fp cursor entry pre inside past path frame increment base
  have p3 : P256At image v (tick+3) 0x1033cc GuardOp.live := p2.step key v rc ep call machine valid fp cursor
    (action := .write GuardOp.live) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row))
    (fun _ f => f)
  exact nestedEntry (p3.guardTo key v rc ep call machine valid fp cursor (op := .branch (.conditional 5) 2 (-78))
    (forWrapper image (fun b => GuardOp.Registered b _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,path.trans branch,ip⟩)

private abbrev tableLoad : ScalarLoad := ⟨0x1033de,5,.sib 4 none 0 (.d8 24),64,3⟩

theorem branchRound {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x1033ce (fun _ => False)) {u} {remaining : Nat}
    (branch : Advances (returnBoundary initial) 6 t u)
    (ip : u.RIP = (if remaining=0 then 0x1033e9 else 0x103340)) :
    P256At image v (tick+(if remaining=0 then 7 else 6)) (if remaining=0 then 0x103425 else 0x103340) (fun _ => False) := by
  let key := p256Key image
  have p3 := StackBlock.runWithin key v rc ep call machine valid fp cursor entry pre.stack inside
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun b => StackBlock b 376 1400 3 0x1033ce 0x1033db) decrement) past
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans path); exact frame.rsp⟩
  have p4 : P256At image v (tick+4) 0x1033de GuardOp.live := p3.atPC.step key v rc ep call machine valid fp cursor
    (action := .write GuardOp.live) (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) (by check_register_row))
    (fun _ f => f)
  have p5 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp cursor entry (by omega) pre.stack inside
    tableLoad (forWrapper image (fun b => tableLoad.Registered b) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    p4 (offset := 352) (fun here => by
      have sp := RegisterEffect.AtPC.keepRegister (reg := 4) cursor p3.atPC p4 p3.position
        (forWrapper image (fun b => ∃ row, b.lookup 0x1033db = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components)
          ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
      change stackPtr _ + 24 = _
      exact scalar_stack_address (frameOffset := 376) sp (by decide) (show 24 ≤ 376 by decide)) (by decide) (by decide)
  have p6 := p5.guardTo key v rc ep call machine valid fp cursor (op := .branch (.conditional 5) 6 (-169))
    (forWrapper image (fun b => GuardOp.Registered b _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,path.trans branch,ip⟩
  by_cases last : remaining=0
  · simp only [if_pos last] at p6 ⊢
    exact nestedEntry (p6.guard key v rc ep call machine valid fp cursor (op := .branch .jump 2 58)
      (forWrapper image (fun b => GuardOp.Registered b _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) (fun _ => rfl))
  · simpa only [if_neg last] using nestedEntry p6

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
