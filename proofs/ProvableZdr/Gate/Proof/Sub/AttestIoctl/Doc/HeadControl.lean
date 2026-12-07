import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DecSolo
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadEntry
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadSwitch

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

abbrev innerSites : List Nat := [0x405f35, 0x405f6f, 0x405fa8, 0x405ffd]
abbrev regular (pc : Nat) : Bool := !innerSites.contains pc && pc != 0x405fee

/-- Include the indexed jump, which has a separate census row. -/
def pcs : List (BitVec 64) := 0x405ef2 :: F405e70.entries.map Prod.fst

private def keeps : StackEffect → Bool
  | .keep | .add _ => true
  | _ => false

private def inside : NextPC → Bool
  | .fall n => pcs.contains n
  | .branch n f => pcs.contains n && f.all pcs.contains
  | _ => false

private def rowOk (p : BitVec 64 × StepKind) : Bool :=
  !regular p.1.toNat || match p.2 with
    | .ord se next => keeps se && inside next
    | .sys => false

private theorem checkedRows : F405e70.entries.all rowOk = true := by decide +kernel

theorem all_decoder : pcs.all (fun p => DecPC p.toNat) = true := by decide +kernel

private theorem keep_stack {se : StackEffect} {x y i es} (ok : keeps se = true)
    (h : se.Holds x y i es) : stackChange ⟨x, .run i, y, es⟩ = .keep := by
  cases se <;> first | exact h.2 | contradiction

private theorem stays_inside {n : NextPC} {x y : KernelState} (ok : inside n = true)
    (h : n.Holds x y) : y.RIP ∈ pcs := by
  cases n with
  | fall next =>
    rw [h.1]
    exact List.contains_iff_mem.mp ok
  | branch next fall =>
    simp only [inside, Bool.and_eq_true] at ok
    obtain ⟨target, opt⟩ := ok
    rcases h.2.2.2.2 with hit | ⟨f, eq, hit, _⟩
    · rw [hit]; exact List.contains_iff_mem.mp target
    · rw [hit]
      rw [eq] at opt
      exact List.contains_iff_mem.mp opt
  | _ => contradiction

/-- An ordinary head instruction stays inside the routine even when called without a valid decoder. -/
theorem control_step {h x w i y es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (member : x.RIP ∈ pcs) (reg : regular x.RIP.toNat = true)
    (step : Engine.step P x (.run i) = .next y es) :
    stackChange ⟨x, .run i, y, es⟩ = .keep ∧ Control.selected y ∧ y.RIP ∈ pcs := by
  rcases List.mem_cons.mp member with ip | tab
  · obtain ⟨row, ⟨_, keep⟩, _, dest⟩ := Census.SpecialRows.step405ef2 inv sel ip step
    have bound := (Sub.Kept.parts_of_inv inv).stack.toSS.switch.bound sel .panicFormat ip
    refine ⟨keep, selected_of_row row sel, ?_⟩
    rw [(dest bound).1]
    exact (by decide +kernel : ∀ i : Fin GateJumpTable.panicFormat.count,
      rodataTarget (GateJumpTable.panicFormat.offset + 8 * i.val) ∈ pcs) ⟨_, bound⟩
  · obtain ⟨⟨p, k⟩, entry, ip⟩ := List.mem_map.mp tab
    change p = x.RIP at ip
    subst p
    have chk := List.all_eq_true.mp checkedRows _ entry
    have spec := F405e70.step_region _ entry inv sel rfl step
    cases k with
    | sys => simp [rowOk, reg] at chk
    | ord se next =>
      simp only [rowOk, reg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at chk
      exact ⟨keep_stack chk.1 spec.2.1, selected_of_row spec.1 sel, stays_inside chk.2 spec.2.2⟩

theorem call_push {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ innerSites) (st : Engine.step P s (.run i) = .next u es) :
    stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, 5⟩ := by
  simp only [innerSites, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with p | p | p | p
  · exact (F405e70.step405f35 inv sel (BitVec.eq_of_toNat_eq p) st).2.1.2
  · exact (F405e70.step405f6f inv sel (BitVec.eq_of_toNat_eq p) st).2.1.2
  · exact (F405e70.step405fa8 inv sel (BitVec.eq_of_toNat_eq p) st).2.1.2
  · exact (F405e70.step405ffd inv sel (BitVec.eq_of_toNat_eq p) st).2.1.2

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
