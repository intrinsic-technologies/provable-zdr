import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Proof.Pid1Prov.RetContinuation

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup

def phaseReadContinuations : List Nat := [0x4038dc, 0x403959, 0x405786]

private theorem phaseReadReturnSites : ∀ pc ∈ phaseReadContinuations,
    ReleasePC.reached pc = true ∧ sealValues pc = [sealWord] ∧
      ∃ caller ∈ phaseReadCallers, previousStart pc = some caller ∧ caller ∈ sealSpillSites ∧
        ReleasePC.reached caller = true ∧ gateCallLength caller = some 5 ∧
        relativeBranchAt caller = some 0x4000c0 ∧
        ((pc ∈ sessionIngress ∧ caller ∈ sessionIngress) ∨ (pc ∈ spillLive ∧ caller ∈ spillLive)) := by
  decide +kernel

/-- A phase read's RET restores the caller's session register or the session
spill and carries the seal word through the wrapper and its kernel calls. -/
theorem readWrapperRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x4000d0) (cont : u.RIP.toNat ∈ phaseReadContinuations)
    (machines : ∀ e ∈ h, MachineInv e.before) (archive : TableArchive gateTable h)
    (frame : ReadReturnFrame h s) (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [ip]; decide +kernel
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have arrived : parentAt u u.RIP := ⟨_, Control.activeContext active.1 active.2, rfl⟩
  obtain ⟨pre, body, _, _, split, _, _, _, _, callerActive, _, previous, _, _, _, _⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  obtain ⟨reached, values, caller, listed, prev, sealSlot, callerReached, len, target, sides⟩ :=
    phaseReadReturnSites _ cont
  have atCaller : f.edge.before.RIP.toNat = caller := Option.some.inj (previous.symm.trans prev)
  have callRow := archive (pre := pre) (tail := body) split callerActive (atCaller ▸ callerReached)
  have frameBytes := frame f atHead (atCaller ▸ listed)
  have byteEq : ∀ a, ReadReturnByte a → Control.gateByte u a = Control.gateByte f.edge.before a := by
    intro a watched
    simpa only [Control.gateByte, ext] using frameBytes a watched
  have word := sealWord_of_table (ctx := ThreadContext.capture f.edge.before) (atCaller ▸ sealSlot) callRow
  have sealU : WordAt u (Control.phaseSP + 0x1c8) 0x5510f1 := by
    refine ⟨word.1, word.2.1, fun j small => (byteEq _ (.inl ?_)).trans (word.2.2 j small)⟩
    change 0x447b98 ≤ 0x447b98 + j ∧ 0x447b98 + j < 0x447ba0
    omega
  have extra : ∀ fact ∈ sealValues u.RIP.toNat,
      fact.Holds (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
    intro fact mem
    rw [values] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact sealWord_iff.mpr sealU
  rcases sides with ⟨dest, source⟩ | ⟨dest, source⟩
  · have base := sessionIngressBase_of_table (ctx := ThreadContext.capture f.edge.before)
      (atCaller ▸ source) callRow
    have saved := liveWrapperRegisters (b := (0x4000ce, Wrappers.pre4000ce)) (by decide +kernel)
      inv machines atHead (atCaller ▸ len) (atCaller ▸ target) (Control.activeContext on.1 on.2)
    exact sessionIngressLanding reached dest
      ((kept .rbx (by decide)).trans ((saved .rbx (by decide)).trans base)) extra
  · have session := sessionWord_of_table (ctx := ThreadContext.capture f.edge.before)
      (atCaller ▸ source) callRow
    refine spillLanding reached dest ⟨session.1, session.2.1, fun j small => ?_⟩ extra
    apply Eq.trans (byteEq _ (.inr ?_)) (session.2.2 j small)
    change 0x447fb0 ≤ 0x447fb0 + j ∧ 0x447fb0 + j < 0x447fb8
    omega

end ProvableZdr.Gate.Proof.Pid1Prov
