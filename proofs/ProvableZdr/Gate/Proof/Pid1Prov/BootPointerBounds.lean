import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400047
import ProvableZdr.Gate.Census.Rows.F400083

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept WriteCensus

private def bootRepInput (e : BootRepEntry) : Row where
  anchors := [Span.at e.init]
  live := [⟨e.init + 7, e.source, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
private theorem bootRepRows : ∀ e ∈ bootRepEntries, (bootRepInput e).closed = true ∧
    e.init + 7 ≤ e.source ∧ regsOK (bootRepInput e) e.source = true := by decide +kernel

private theorem bootRepInit {b} (member : b ∈ bootRepEntries) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP.toNat = b.init)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = BitVec.ofNat 64 b.address := by
  have small : ∀ e ∈ bootRepEntries, e.init < 2^64 := by decide
  have pos : s.RIP = BitVec.ofNat 64 b.init := SlotLoops.ripOf ip (small _ member)
  have mi := inv.endpoint.refined.machine
  simp only [bootRepEntries, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with eq | eq | eq | eq | eq <;> subst b
  · exact (F400014.row40002d.step mi sel pos step).1.writes
  · exact (F400047.row400049.step mi sel pos step).1.writes
  · exact (F400047.row40005c.step mi sel pos step).1.writes
  · exact (F400047.row40006f.step mi sel pos step).1.writes
  · exact (F400083.row400096.step mi sel pos step).1.writes

private def fixedRepInputPointer (pc address : Nat) : Bool :=
  fixedPointerOperand pc && (pointerStoreAt pc).any fun site => match site.kind with
    | .rep width => site.alternatives.any fun a => a.caller.isNone &&
        a.object.start == ⟨.constant address, 0⟩ && decide (width ≤ a.object.capacity ∧ address + a.object.capacity ≤ 2^64)
    | _ => false

private theorem fixedRepInputLanding {h u address}
    (checked : fixedRepInputPointer u.RIP.toNat address = true)
    (reached : ReleasePC.reached u.RIP.toNat = true) (dst : (u.regValue .rdi).toNat = address) :
    HoldsAt gateTable h u (ThreadContext.capture u) := by
  simp only [fixedRepInputPointer, Bool.and_eq_true] at checked
  obtain ⟨fixed, ptr⟩ := checked
  let ctx := ThreadContext.capture u
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind] at ptr <;> try contradiction
    case rep width =>
      obtain ⟨alt, listed, ok⟩ := List.any_eq_true.mp ptr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨caller, base⟩, wide, bound⟩ := ok
      have none : alt.caller = none := Option.isNone_iff_eq_none.mp caller
      apply table_of_pointer (ctx := ctx) found listed _ (fixedPointerOperand_landing reached fixed)
      refine ⟨by simp [PointerAlternative.Case, none], ?_, by simp [PointerAlternative.Case]⟩
      intro p mem
      obtain rfl := List.mem_singleton.mp mem
      rw [kind]
      refine ⟨address, (base ▸ ⟨_, rfl, rfl⟩), bound, ?_⟩
      rintro _ ⟨_, j, small, rfl⟩
      change address ≤ (u.regValue .rdi + BitVec.ofNat 64 j).toNat ∧
        (u.regValue .rdi + BitVec.ofNat 64 j).toNat < address + alt.object.capacity
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, dst, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega : address + j < 2^64)]
      omega

theorem bootRepPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : bootRepPointerPair s.RIP.toNat u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨b, member, both⟩ := List.any_eq_true.mp pair
  simp only [Bool.and_eq_true, beq_iff_eq] at both
  obtain ⟨before, after⟩ := both
  obtain ⟨closed, lo, keeps⟩ := bootRepRows _ member
  have holds := SlotLoops.holds_of_src closed rfl rfl inv src
  have live : ∃ p ∈ (bootRepInput b).live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_cons_self, SlotLoops.on_in (before ▸ lo) (by exact before.symm ▸ Nat.le_refl _)⟩
  obtain ⟨pre, e, v, tail, j, cut, old, decision, sel, anchor, regs, _⟩ := holds _ (here_capture on) live
  have init := (after_edge (cut ▸ inv.reached)).1
  rw [decision] at init
  have base : s.regValue .rdi = BitVec.ofNat 64 b.address := by
    rw [show s.regValue .rdi = (ThreadContext.capture s).get .rdi from rfl, regs .rdi (by simp [bootRepInput])]
    rcases anchor with ⟨_, a, mem, placed⟩ | ⟨_, mem, _⟩
    · obtain rfl := List.mem_singleton.mp mem
      have lower : b.init ≤ e.before.RIP.toNat := placed.1
      have upper : e.before.RIP.toNat ≤ b.init := placed.2.1
      have ip := Nat.le_antisymm upper lower
      exact bootRepInit member old sel ip init
    · simp [bootRepInput] at mem
  have preserved : u.regValue .rdi = s.regValue .rdi :=
    own_regs (before ▸ keeps) inv on rfl step .rdi (by simp [bootRepInput])
  have «ends» : ∀ a ∈ bootRepEntries, fixedRepInputPointer a.target a.address = true ∧
      a.address < 2^64 := by decide +kernel
  obtain ⟨checked, small⟩ := «ends» _ member
  exact fixedRepInputLanding (after ▸ checked) reached (by
    rw [preserved, base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small])

end ProvableZdr.Gate.Proof.Pid1Prov
