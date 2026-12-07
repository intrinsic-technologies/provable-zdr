import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import X86Proofs.Refine.Regions

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup WriteCensus

def sessionReturnStores : List (Nat × BitVec 64 × Nat) := [
  (0x402c02, 0x1030b1, 4), (0x4039a1, 0x3058, 8)]

private def sessionStoreAlternative : PointerAlternative := ⟨none, FixedObject.session.objectBound⟩

/-- Both return sites immediately store through the restored session base. -/
theorem sessionReturnStoreLanding {h s ctx d n} (row : (ctx.RIP.toNat, d, n) ∈ sessionReturnStores)
    (rbx : ctx.get .rbx = 0x44e040) : HoldsAt gateTable h s ctx := by
  let site : PointerStore := ⟨.regDisp 3 d n, [sessionStoreAlternative]⟩
  have rows : ∀ r ∈ sessionReturnStores,
      pointerStoreAt r.1 = some ⟨.regDisp 3 r.2.1 r.2.2, [sessionStoreAlternative]⟩ ∧
        r.2.1.toNat + r.2.2 ≤ FixedObject.session.objectBound.capacity ∧
        ReleasePC.reached r.1 = true ∧ (wrapperState r.1).isNone = true ∧ r.1 ∉ sessionBlock ∧
        r.1 ∉ drawPrelude ∧ r.1 ∉ retryBody ∧ r.1 ∉ sessionIngress ∧ r.1 ∉ spillLive ∧
        r.1 ∉ sealR15Sites ∧ r.1 ∉ sealSpillSites ∧ r.1 ≠ 0x401450 ∧ r.1 ≠ 0x401458 := by
    intro r hit
    simp only [sessionReturnStores, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact ⟨rfl, by decide +kernel⟩
  obtain ⟨found, fits, reached, wrapper, session, prelude, retry, ingress, spill, r15, word, draw⟩ :=
    rows _ row
  have base := fixedLanding (h := h) (s := s) (ctx := ctx)
    reached (Option.isNone_iff_eq_none.mp wrapper) session prelude retry ingress spill r15 word draw
  refine table_of_pointer (site := site) found (alt := sessionStoreAlternative)
    List.mem_cons_self ?_ base
  exact ⟨by simp [sessionStoreAlternative, PointerAlternative.Case],
    fun pair hit => by
      obtain rfl := List.mem_singleton.mp hit
      exact sessionDispCovers fits rbx,
    by simp [PointerAlternative.Case]⟩

theorem killRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x400297) (cont : u.RIP = 0x4039a1)
    (base : KillReturnBase h s) (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [ip]; decide +kernel
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have arrived : parentAt u 0x4039a1 := ⟨_, Control.activeContext active.1 active.2, cont⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, previous, _, _, _, _⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  have caller : f.edge.before.RIP = 0x40399c :=
    BitVec.toNat_inj.mp (Option.some.inj (previous.symm.trans
      (show previousStart 0x4039a1 = some 0x40399c by decide +kernel)))
  apply sessionReturnStoreLanding (ctx := ThreadContext.capture u) (d := 0x3058) (n := 8)
  · change (u.RIP.toNat, (0x3058 : BitVec 64), 8) ∈ sessionReturnStores
    rw [cont]; decide
  · exact (kept .rbx (by decide)).trans (base on ip f atHead caller)

end ProvableZdr.Gate.Proof.Pid1Prov
