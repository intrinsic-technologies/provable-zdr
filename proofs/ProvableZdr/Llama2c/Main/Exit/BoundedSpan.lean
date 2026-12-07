import ProvableZdr.Llama2c.Main.Exit.TraceCursor

namespace ProvableZdr.Llama2c.Main.Exit.Trace

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A block mask is accompanied by evidence for exactly the blocks it accepts. -/
def Certified (mask : Sym → Nat → Bool) : Prop := ∀ {f b F body}, mask f b = true →
  image.func f = some F → F.blocks b = some body → CheckedBlock f b body

noncomputable def marked (mask : Sym → Nat → Bool) (p : Point) : Bool :=
  match image.func p.fn with
  | some F => mask p.fn p.label && decide (p.index < (F.counts p.label).length)
  | none => false

/-- Can a bounded path to this endpoint pass an unchecked instruction? Unknown
    targets count as possible. Spurious control paths can increase the answer. -/
noncomputable def unchecked (mask : Sym → Nat → Bool) (finish : Point) : Nat → Bool → Point → Bool
  | 0, seen, p => seen && decide (p = finish)
  | fuel+1, seen, p => (seen && decide (p = finish)) ||
    (successors p).any (fun candidate => match candidate with
      | none => true
      | some q => unchecked mask finish fuel (seen || !marked mask p) q)

private theorem observedStep {mask t u} (cert : Certified mask) (origin : Origin t)
    (good : marked mask (point t) = true) (go : t.step image = .next u) :
    OrdinaryPC t ∧ ExpiryLocal code t.cursor.body ∧ NativeStore t.cursor.store u.cursor.store := by
  obtain ⟨⟨F,body,found,block,_,guard,loc⟩⟩ := origin
  simp only [marked,point,found,Bool.and_eq_true] at good
  have c := cert good.1 found block
  refine ⟨c.pc found t rfl rfl (of_decide_eq_true good.2),loc c.local_,?_⟩
  by_cases inner : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · rename_i cur advance
      cases go
      exact ((guard c.stores).advance advance).2
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact (guard c.stores).finish (transfer_store go)

private theorem checkedPath {mask t u n} (cert : Certified mask) (steps : StepsN image n t u) :
    ∀ fuel seen, n ≤ fuel → Origin t → unchecked mask (point u) fuel seen (point t) = false →
      seen = false ∧ ShutdownWalk (·=u) n t := by
  induction steps with
  | zero t =>
    rintro fuel seen _ _ ok
    cases fuel with
    | zero => exact ⟨by simpa only [unchecked,decide_true,Bool.and_true] using ok,.stop rfl⟩
    | succ fuel =>
      have ok' := (Bool.or_eq_false_iff.mp ok).1
      exact ⟨by simpa only [decide_true,Bool.and_true] using ok',.stop rfl⟩
  | @succ n t v u go steps ih =>
    rintro fuel seen limit origin ok
    cases fuel with
    | zero => omega
    | succ fuel =>
      have all := (Bool.or_eq_false_iff.mp ok).2
      have each := List.any_eq_false.mp all
      rcases follow origin go with unknown | ⟨chosen,next⟩
      · exact False.elim (each none unknown rfl)
      · have ok' : unchecked mask (point u) fuel (seen || !marked mask (point t)) (point v) = false :=
          Bool.eq_false_iff.mpr (each (some (point v)) chosen)
        obtain ⟨before,tail⟩ := ih fuel _ (by omega) next ok'
        obtain ⟨previous,clean⟩ := Bool.or_eq_false_iff.mp before
        have yes : marked mask (point t) = true := by cases h : marked mask (point t) <;> simp_all only [Bool.not_false,Bool.true_eq_false,not_false_eq_true]
        obtain ⟨pc,locality,store⟩ := observedStep cert origin yes go
        exact ⟨previous,.move pc locality go store tail⟩

/-- Upgrade the original native StepsLe packet without changing its physical
    endpoint. Only paths within the packet's budget and ending at its actual
    continuation need instruction, memory and expiry certificates. -/
theorem spanOfChecked {mask bound t u} (cert : Certified mask) (steps : StepsLe image bound t u)
    (origin : Origin t) (check : unchecked mask (point u) bound false (point t) = false) : Span bound t u := by
  obtain ⟨n,le,path⟩ := steps
  exact ⟨n,le,(checkedPath cert path _ _ le origin check).2⟩

end ProvableZdr.Llama2c.Main.Exit.Trace
