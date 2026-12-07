import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply.Machine.Loop
open InverseWalk
attribute [local instance] bodyBindings

private abbrev slot : Window := ⟨.read,.operand (.sib 4 none 0 .none) 0x103311,8⟩
private abbrev cmp {σ} [PhysicalMemory σ] (s : X86.State σ) := cmpMREffect 0x10330d 4 64 13 (.sib 4 none 0 .none) s

private theorem counterRow : ScalarRow table 0x10330d slot .none .tested cmp := by
  apply ScalarRow.ofMatched (proc := cmp) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have same : cmp r = cmp k := by
      change ({rip := _, flags := some (.ofStatusFlags (cmpSpec (slot.word r) (r.GPR[gprIndex 13])))} : Effect) =
        {rip := _, flags := some (.ofStatusFlags (cmpSpec (slot.word k) (k.GPR[gprIndex 13])))}
      rw [word,regs]
    refine ⟨rfl,rfl,fun f _ => ?_⟩
    cases f <;> exact ⟨_,rfl,by rw [←same]; rfl⟩
  · intro r
    intro wr mem
    cases mem

/-- Compare the counter at RSP with R13. The watched stack word and the register
determine the flags consumed by the loop branch. -/
theorem compareCounter {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (pre : Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (past : start ≤ tick)
    (atCmp : Sec1.StackAt (w := w) (key := p256Key image) v s tick 0x10330d (fun _ => False) 376) :
    P256At image v (tick+1) 0x103311 GuardOp.live := by
  apply atCmp.atPC.advance cursor
  intro r p k here i
  have pos : slot.addr.eval r = stackPtr s-376 := by
    change stackPtr r + 0 = _
    exact (BitVec.add_zero _).trans (atCmp.position here)
  have operand := calleeSlotOperand v fp cursor (keyResidentAtEntry w v rc ep call fp) here entry past pre.stack inside
    (offset := 376) (size := 8) (by decide) (by decide)
  have prep : slot.Prepared (w := w) v r := by
    refine ⟨?_,?_,by simp⟩
    · change MemReadable r (slot.addr.eval r) 8
      exact pos ▸ operand.1
    · exact pos ▸ operand.2
  obtain ⟨t,q,u,own,ready,held⟩ := ScalarRow.run image v rc ep call machine valid fp cursor here
    (forWrapper image (fun tbl => ScalarRow tbl 0x10330d slot .none .tested cmp) counterRow)
    (atCmp.atPC.rip here) (atCmp.atPC.paired.2 here) prep i
  exact ⟨t,q,u,own,ready,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
