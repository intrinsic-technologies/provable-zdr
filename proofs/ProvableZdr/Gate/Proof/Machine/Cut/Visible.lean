import ProvableZdr.Gate.Proof.Machine.Cut.Start

/-! `PcCut` at every reachable state with a visible PID-1 context. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The program counters `PcCut` constrains. -/
def CutPc (rip : BitVec 64) : Bool :=
  rip == BitVec.ofNat 64 ReleasePC.readFrame ||
  [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES].contains rip.toNat ||
  ReleasePC.frameWrites.contains rip.toNat || rip.toNat == ReleasePC.pause || rip == 0x4003b0

theorem cutPc_away : ∀ p ∈ syscallPCs, CutPc (BitVec.add p 2) = false := by
  simp only [syscallPCs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

theorem pcCut_off {h w s ctx} (off : CutPc ctx.RIP = false) : PcCut h w s ctx := by
  simp only [CutPc, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem,
    decide_eq_false_iff_not] at off
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := off
  exact ⟨fun pc => (a pc).elim, fun pc => (b pc).elim, fun pc => (c pc).elim,
    fun pc => (d pc).elim, fun pc => (e pc).elim⟩

theorem prior_of_prefix {g g' x t w} (inv : Invariant installed g t w) (split : g = g' ++ [x])
    (machineOf : ∀ {g t w'}, Invariant installed g t w' → MachineInv t) :
    ∃ w0, Invariant installed g' x.before w0 ∧ MachineInv x.before := by
  subst split
  obtain ⟨w0, i0⟩ := inv.prefix g'.length x (by simp)
  rw [List.take_left' rfl] at i0
  exact ⟨w0, i0, machineOf i0⟩

/-- `PcCut` at a reachable state with a visible PID-1 context, from the PID-1 run census. -/
theorem pcCut_visible_of (census : Pid1Phase.Pid1RunCensus) {h s w ctx}
    (machineOf : ∀ {g t w'}, Invariant installed g t w' → MachineInv t)
    (prefixOf : ∀ {g t w'}, Invariant installed g t w' → PrefixData t.external ∧ NoKvmDevice t.external)
    (inv : Invariant installed h s w) (shown : Control.scrubContext s = some ctx) :
    PcCut h w s ctx := by
  cases onPc : CutPc ctx.RIP with
  | false => exact pcCut_off onPc
  | true =>
    have away : ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2 := by
      intro p mem eq
      have := cutPc_away p mem
      rw [← eq, onPc] at this
      cases this
    have machines : ∀ e ∈ h, MachineInv e.before := by
      intro e mem
      obtain ⟨n, pos⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨w0, i0⟩ := inv.prefix n e pos
      exact machineOf i0
    refine carry_visible (Q := fun g t => ∀ w', Invariant installed g t w' → PcCut g w' t ctx)
      away ?_ ?_ inv machines (machineOf inv) shown w inv
    · intro g t _ _ _ sc st w'' inv''
      exact pcCut_start_of census inv'' sc st (fun g' x split => prior_of_prefix inv'' split machineOf)
    · intro g x w' invb mib step pi sc q w'' inv''
      exact pcCut_idle invb inv'' mib (prefixOf invb).1 (prefixOf invb).2 step pi sc (q w' invb)

end ProvableZdr.Gate.Proof.Cut
