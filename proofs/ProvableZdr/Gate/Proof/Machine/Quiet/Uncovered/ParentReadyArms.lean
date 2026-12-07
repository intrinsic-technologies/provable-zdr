import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyGuard
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyArmsRow

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept Pid1Entries

/-- The three READY dispatch decisions exclude every other arm, including the two data writers.
This is the source-facts version of `Pid1Entries.readyArms_never`. -/
theorem arms_never {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx) :
    ¬ ∃ p ∈ readyArms.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_regs_src readyArms readyArms_closed (by simp [readyArms]) rfl
    (by simp [readyArms]) inv src
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ readyArms.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [readyArms] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have step0 := PhaseSrc.anchor_step inv hEq dec
  have src0 := src_prefix src hEq
  have m0 := inv0.endpoint.refined.machine
  -- the branch's destination is off the row
  have off {d : BitVec 64} (dest : e0.after.RIP = d) (sel : Control.selected e0.after)
      (offRow : (readyArms.live ++ readyArms.anchors).all
        (fun p => !(decide (p.lo ≤ d.toNat) && decide (d.toNat ≤ p.hi))) = true)
      (reached : ReleasePC.reached d.toNat = true) : False := by
    obtain ⟨g, p, pm, pon⟩ := after_anchor_on inv here on hEq stay sel (by rw [dest]; exact reached)
    exact not_on_of_all offRow (congrArg BitVec.toNat dest) ⟨p, pm, pon⟩
  simp only [readyArms, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl | rfl
  · have ip0 : e0.before.RIP = 0x4011ba := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have flag := ja inv0 src0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 7 0xed).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012ad) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)
  · have ip0 : e0.before.RIP = 0x4012b3 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have flag := je inv0 src0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 4 0x1926).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012b9) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)
  · have ip0 : e0.before.RIP = 0x4012bf := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have flag := jne inv0 src0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x4518) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 5 0x4518).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012c5) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)


end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
