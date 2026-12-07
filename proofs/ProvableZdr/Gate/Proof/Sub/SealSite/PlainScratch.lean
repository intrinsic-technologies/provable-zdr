import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Sub.Kept.LibStores
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

private def scratchRdi : Row where
  anchors := [.at 0x4038f3]
  live := [⟨0x4038fb, 0x40390a, []⟩, ⟨0x4066d0, 0x4066d3, [0x40390a]⟩]
  regs := [.rdi]

private def scratchRdx : Row where
  anchors := [.at 0x4066d3 [0x40390a]]
  live := [⟨0x4066d6, 0x40670f, [0x40390a]⟩]
  regs := [.rdx]

private theorem scratch_rdi (source : ReachedSource) {h s w v} (inv : Invariant installed h s w)
    (here : Here s v) (on : ∃ p ∈ scratchRdi.live, onSpan h v p) : v.get .rdi = 0x447bb0 := by
  have holds := Row.holds_regs_src scratchRdi (by decide +kernel) (by simp [scratchRdi])
    rfl (by simp [scratchRdi]) inv (source inv)
  obtain ⟨_, s0, u, i, es, _, ia, sel, ⟨p, mem, lo, hi, _⟩, run, regs⟩ := since_regs rfl inv (holds _ here on)
  cases (List.mem_singleton.mp mem : p = Span.at 0x4038f3)
  have ip : s0.RIP = 0x4038f3 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have eff := (F4011a0P10.row4038f3.step ia.endpoint.refined.machine sel ip run).1
  have ptr : u.regValue .rdi = s0.regValue .rsp + 0x1e0 := eff.writes
  rw [regs _ (by simp [scratchRdi]), ptr, phaseRsp_eq ia.endpoint.refined.machine sel ip (.inl (by decide))]
  rfl

private theorem scratch_rdx (source : ReachedSource) {h s w v} (inv : Invariant installed h s w)
    (here : Here s v) (on : ∃ p ∈ scratchRdx.live, onSpan h v p) : v.get .rdx = 0x447bb0 := by
  have holds := Row.holds_regs_src scratchRdx (by decide +kernel) (by simp [scratchRdx])
    rfl (by simp [scratchRdx]) inv (source inv)
  obtain ⟨_, s0, u, i, es, _, ia, sel, ⟨p, mem, lo, hi, chain⟩, run, regs⟩ := since_regs rfl inv (holds _ here on)
  cases (List.mem_singleton.mp mem : p = Span.at 0x4066d3 [0x40390a])
  have ip : s0.RIP = 0x4066d3 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have eff := (F4066d0.row4066d3.step ia.endpoint.refined.machine sel ip run).1
  have ptr : u.regValue .rdx = s0.regValue .rdi := eff.writes
  rw [regs _ (by simp [scratchRdx]), ptr]
  exact scratch_rdi source ia (here_capture sel) ⟨⟨0x4066d0, 0x4066d3, [0x40390a]⟩, by simp [scratchRdi],
    by change 0x4066d0 ≤ s0.RIP.toNat; rw [ip]; decide,
    by change s0.RIP.toNat ≤ 0x4066d3; rw [ip]; decide, chain⟩

private theorem scratch_lower (source : ReachedSource) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pcs : s.RIP.toNat ∈ [0x406704, 0x406709, 0x40670f])
    (chain : [0x40390a] <+: callSites h) : 0x447bb0 ≤ (s.regValue .rdi).toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
  have stos : (ThreadContext.capture s).RIP.toNat ∈ ReleasePC.stos := by
    change s.RIP.toNat ∈ _; rcases pcs with e | e | e <;> rw [e] <;> decide
  obtain ⟨start, count, byte, prog⟩ := inv.endpoint.refined.machine.scrub.stos _ (Control.activeContext sel.1 sel.2) stos
  have rdx := scratch_rdx source inv (here_capture sel)
    ⟨⟨0x4066d6, 0x40670f, [0x40390a]⟩, by simp [scratchRdx],
      by change 0x4066d6 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x40670f; omega, chain⟩
  rcases prog.region with ⟨rec, _⟩ | ⟨site, ip, _⟩ | ⟨_, st, _⟩
  · rw [show (ThreadContext.capture s).RIP.toNat = s.RIP.toNat from rfl] at rec
    rcases pcs with e | e | e <;> rw [e] at rec <;> exact absurd rec (by decide)
  · have n := congrArg BitVec.toNat ip
    change s.RIP.toNat = _ at n
    rcases pcs with e | e | e <;> rw [e] at n <;> cases site <;> exact absurd n (by decide)
  · have lower := prog.lower
    rw [st, rdx] at lower
    exact lower

private theorem scratch_store (source : ReachedSource) {pc : BitVec 64} {width : Nat}
    (spec : WriteSpec pc (.rep width)) (small : width ≤ 8) (member : pc.toNat ∈ [0x406704, 0x406709, 0x40670f])
    (caller : Mem2.live.all (fun p => !(decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi)) ||
      p.chain == [0x40390a]) = true) : OwnStepKeeps Mem2 pc.toNat := by
  intro h s w i u es inv _ _ sel atPC on run a q
  have lo := scratch_lower source inv sel (atPC ▸ member) (chain_of_on caller atPC on)
  refine (spec inv sel (BitVec.toNat_inj.mp atPC) run).1 a ?_
  intro may
  obtain ⟨p, mem, min, max⟩ := q
  simp only [Mem2, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases LibStores.rep_addr lo small may with below | above <;>
    rcases mem with rfl | rfl | rfl <;> dsimp at min max <;> omega

/-- The scratch memset leaves the record pointer, status word and marker count below
its destination. -/
theorem mem2_holds (source : ReachedSource) : RowHolds Mem2 := by
  intro h s w inv
  apply Row.holds_src Mem2 Mem2_closed _ _ (by simp [Mem2]) inv (source inv)
  · intro pc mem
    simp only [Mem2, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact scratch_store source SpecialRows.w406704 (by decide) (by decide) (by decide +kernel)
    · exact scratch_store source SpecialRows.w406709 (by decide) (by decide) (by decide +kernel)
    · exact scratch_store source SpecialRows.w40670f (by decide) (by decide) (by decide +kernel)
  · intro p mem
    open Pid1Entries.Phase in
      have rows : Mem2.live.all (fun p => noSys p && noCrypto p) = true := by decide +kernel
    exact Pid1Entries.Phase.calls_quiet (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows p mem)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows p mem)).2

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
