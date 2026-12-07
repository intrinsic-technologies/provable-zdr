import ProvableZdr.Gate.Census.Prov.ForkGuard

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.F4011a0P09 Receive
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

private abbrev path := privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.postClock
private noncomputable abbrev rows := privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.ordinaryRows

/-- The particular return whose registers the deadline checks consumed. -/
def ClockOrigin (s : KernelState) (h : List Edge) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ e.before = s ∧ Control.selected s ∧ s.RIP = 0x4036e0 ∧
    ∀ x ∈ e :: tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests

theorem ClockOrigin.snoc {s h} (start : ClockOrigin s h) (e : Edge)
    (quiet : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    ClockOrigin s (h ++ [e]) := by
  obtain ⟨pre,first,tail,rfl,was,on,pc,rows⟩ := start
  refine ⟨pre,first,tail ++ [e],by simp,was,on,pc,?_⟩
  intro x mem
  change x ∈ (first :: tail) ++ [e] at mem
  exact (List.mem_append.mp mem).elim (rows x) (fun last => List.mem_singleton.mp last ▸ quiet)

private theorem keepsR13 (row : FastEffectSite) (listed : row ∈ rows) (state : KernelState) :
    Component.reg 13 ∉ (row.effect state).components := by
  change row ∈ [row4036e0,row4036e9,row4036f1,row4036fa,row403702,row40370f,row40371c,
    row403725,row403732,row40373b,row403745,row403748,row40374b,row403758,
    row403761,row403764,row40376b,row40376e,row403772,row403776,row403779,
    row403780,row403783,row403786,row403789,row40378c,row403794,row40379c] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact of_decide_eq_true rfl

private theorem rowState (j : Fin path.steps) {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (ip : s.RIP = path.pc j.val) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .r13 = s.regValue .r13 := by
  rcases (privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.covered) j with row | jump
  · obtain ⟨r,mem,eq⟩ := List.mem_map.mp (List.elem_iff.mp row)
    obtain ⟨effect,_,ext⟩ := r.step inv.endpoint.refined.machine on (ip.trans (BitVec.toNat_inj.mp eq).symm) run
    exact ⟨by unfold KernelTables; rw [ext],effect.agrees.agree (.reg 13) (keepsR13 r mem _) rfl⟩
  · obtain ⟨f,_,checked⟩ := List.any_eq_true.mp jump
    have range := (by decide +kernel : ∀ j : Fin path.steps,
      0x400000 ≤ (path.pc j.val).toNat ∧ (path.pc j.val).toNat < 0x407000) j
    obtain ⟨_,ext,regs,_⟩ := jumpForm_step_exact f inv.endpoint.refined.machine on
      (ip ▸ range.1) (ip ▸ range.2) (ip ▸ checked) run
    exact ⟨by unfold KernelTables; rw [ext],congrArg (fun rs => rs[13]) regs⟩

end ProvableZdr.Gate.Proof.Census.Prov
