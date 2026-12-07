import ProvableZdr.Gate.CryptoBridge.Walk.RegisterMemory
import P256.Proofs.Projective.Double.Epilogue

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Double P256.Proofs.Program.ScalarFrame
attribute [local instance] bodyBindings

/-- Release the 312-byte frame, restore all six ABI registers and return
through the lookup caller's original stack word. -/
theorem returnRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before length s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s) (run : Advances (returnBoundary initial) length s t)
    (pre : CalleePre s (returnBoundary initial) 0x105d80 0 96 1016 .rdi) (frame : FrameState s t 96 1016 728)
    (ip : t.RIP = 0x1064e5) (stack : ∀ a, (Stack.region s 1016).Contains a → p256Owned w e a)
    (base : P256At image v (before+length) 0x1064e5 live) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ CalleeResult s u (returnBoundary initial) 96 1016 ∧
      u.external = t.external ∧ P256At image v (before+length+8) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  let tick := before+length
  let same (j : Nat) := ∀ {a p k}, KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after (tick+j) a p k → a.external = t.external
  have toT := enter.trans run
  have m0 : same 0 := by
    intro a p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    rfl
  have adj : P256At image v (tick+1) 0x1064ec (fun _ => False) :=
    base.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b 0x1064e5 0x1064ec (.write (fun _ => False))) (by check_register_row))
      (fun _ h => h)
  have m1 : same 1 := keepRegisterMemory (image := image) src base adj m0 ⟨_,rfl,fun _ => rfl⟩
  obtain ⟨start,one,sp⟩ := epilogue_first pre frame ip
  have p1 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack adj (depth := 40)
    (forWrapper image (fun b => StackPop.Registered b 0x1064ec 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans one)))
      rwa [eq]) (by decide)
  have m2 : same 2 := keepRegisterMemory (image := image) src adj p1.1 m1 ⟨_,rfl,fun _ => rfl⟩
  have p2 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p1.1 (depth := 32)
    (forWrapper image (fun b => StackPop.Registered b 0x1064ed 2 12) (StackRow.register rfl rfl rfl))
    p1.2 (by decide)
  have m3 : same 3 := keepRegisterMemory (image := image) src p1.1 p2.1 m2 ⟨_,rfl,fun _ => rfl⟩
  have p3 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p2.1 (depth := 24)
    (forWrapper image (fun b => StackPop.Registered b 0x1064ef 2 13) (StackRow.register rfl rfl rfl))
    p2.2 (by decide)
  have m4 : same 4 := keepRegisterMemory (image := image) src p2.1 p3.1 m3 ⟨_,rfl,fun _ => rfl⟩
  have p4 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p3.1 (depth := 16)
    (forWrapper image (fun b => StackPop.Registered b 0x1064f1 2 14) (StackRow.register rfl rfl rfl))
    p3.2 (by decide)
  have m5 : same 5 := keepRegisterMemory (image := image) src p3.1 p4.1 m4 ⟨_,rfl,fun _ => rfl⟩
  have p5 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p4.1 (depth := 8)
    (forWrapper image (fun b => StackPop.Registered b 0x1064f3 2 15) (StackRow.register rfl rfl rfl))
    p4.2 (by decide)
  have m6 : same 6 := keepRegisterMemory (image := image) src p4.1 p5.1 m5 ⟨_,rfl,fun _ => rfl⟩
  have p6 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p5.1 (depth := 0)
    (forWrapper image (fun b => StackPop.Registered b 0x1064f5 1 5) (StackRow.register rfl rfl rfl))
    p5.2 (by decide)
  have m7 : same 7 := keepRegisterMemory (image := image) src p5.1 p6.1 m6 ⟨_,rfl,fun _ => rfl⟩
  obtain ⟨u,eight,result,mem⟩ := epilogue_exact pre frame ip ⟨length,run⟩
  refine ⟨u,eight,result,mem,?_⟩
  apply RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src enter (by dsimp [tick]; omega)
    pre.stack stack p6.1 (depth := 0)
    (forWrapper image (fun b => ∃ row, b.lookup 0x1064f6 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    _ (by decide) (inProgram_low pre.returnInProgram)
  intro r p k here
  have sp : stackPtr r = stackPtr s := by simpa using p6.2 here
  refine ⟨by simpa using sp,?_⟩
  change memLoad r.external (stackPtr r) 64 = _
  rw [sp,m7 here]
  exact frame.returnAddress

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
