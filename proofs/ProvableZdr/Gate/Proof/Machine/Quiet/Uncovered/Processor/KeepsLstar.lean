import LinuxUser.Attempt
import LinuxUserProofs.Generated.Rules
import X86Proofs.Core.Oracle
import X86Proofs.Core.Runtime

/-! # `IA32_LSTAR` preservation combinators for generated `X86` definitions

Defines `Keeps` / `PKeeps` for `X86.State.IA32_LSTAR`, monad combinators,
fixpoint admissibility for `PartialLoop.forIn` and `Handle_Exception`, and
base lemmas for `UNSPECIFIED`, `Platform.translate`, and `Platform.deliver`. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsLstar

open X86 X86.Runtime X86.Helpers X86.Machine
open LinuxUser LinuxUser.Machine LinuxUserProofs

/-- A `SpecM` action preserves `IA32_LSTAR`. -/
def Keeps {ε σ α : Type} (m : SpecM ε (X86.State σ) α) : Prop :=
  ∀ s, (m.run s).2.IA32_LSTAR = s.IA32_LSTAR

/-- A `PartialSpecM` action preserves `IA32_LSTAR` whenever it terminates. -/
def PKeeps {ε σ α : Type} (m : PartialSpecM ε (X86.State σ) α) : Prop :=
  ∀ s r t, m.run s = some (r, t) → t.IA32_LSTAR = s.IA32_LSTAR

/-! ### Monad combinator lemmas (`SpecM`) -/

theorem keeps_pure {ε σ α : Type} (a : α) : Keeps (pure a : SpecM ε (X86.State σ) α) :=
  fun _ => rfl

theorem keeps_get {ε σ : Type} : Keeps (get : SpecM ε (X86.State σ) (X86.State σ)) :=
  fun _ => rfl

theorem keeps_throw {ε σ α : Type} (e : Error ε) : Keeps (throw e : SpecM ε (X86.State σ) α) :=
  fun _ => rfl

theorem keeps_modify {ε σ : Type} (f : X86.State σ → X86.State σ)
    (hf : ∀ s, (f s).IA32_LSTAR = s.IA32_LSTAR) :
    Keeps (modify f : SpecM ε (X86.State σ) Unit) :=
  fun s => hf s

theorem keeps_modifyGet {ε σ α : Type} (f : X86.State σ → α × X86.State σ)
    (hf : ∀ s, (f s).2.IA32_LSTAR = s.IA32_LSTAR) :
    Keeps (modifyGet f : SpecM ε (X86.State σ) α) :=
  fun s => hf s

theorem keeps_bind {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (k : α → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hk : ∀ a, Keeps (k a)) : Keeps (x >>= k) := by
  intro s
  change ((x >>= k) s).2.IA32_LSTAR = s.IA32_LSTAR
  rw [LinuxUserProofs.Generated.run_bind]
  cases h : x s with
  | mk r s' =>
    have h1 : s'.IA32_LSTAR = s.IA32_LSTAR := by simpa [SpecM, ExceptT.run, h] using hx s
    cases r with
    | error e => exact h1
    | ok a => exact (hk a s').trans h1

theorem keeps_seqRight {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (y : Unit → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hy : Keeps (y ())) : Keeps (SeqRight.seqRight x y) :=
  keeps_bind x (fun _ => y ()) hx (fun _ => hy)

theorem keeps_seqLeft {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (y : Unit → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hy : Keeps (y ())) : Keeps (SeqLeft.seqLeft x y) :=
  keeps_bind x (fun a => y () >>= fun _ => pure a) hx
    (fun a => keeps_bind (y ()) (fun _ => pure a) hy (fun _ => keeps_pure a))

theorem keeps_map {ε σ α β : Type} (f : α → β) (x : SpecM ε (X86.State σ) α)
    (hx : Keeps x) : Keeps (f <$> x) := by
  intro s
  have h1 := hx s
  change (ExceptT.map f x s).2.IA32_LSTAR = s.IA32_LSTAR
  simp only [ExceptT.map, ExceptT.mk, bind, StateT.bind, pure]
  cases h : x s with
  | mk r s' =>
    have h1' : s'.IA32_LSTAR = s.IA32_LSTAR := by simpa [SpecM, ExceptT.run, h] using h1
    cases r <;> exact h1'

theorem keeps_tryCatch {ε σ α : Type} (x : SpecM ε (X86.State σ) α)
    (h : Error ε → SpecM ε (X86.State σ) α) (hx : Keeps x) (hh : ∀ e, Keeps (h e)) :
    Keeps (tryCatch x h) := by
  intro s
  change ((tryCatch x h) s).2.IA32_LSTAR = s.IA32_LSTAR
  rw [LinuxUserProofs.Generated.run_try]
  cases hxr : x s with
  | mk r s' =>
    have h1 : s'.IA32_LSTAR = s.IA32_LSTAR := by simpa [SpecM, ExceptT.run, hxr] using hx s
    cases r with
    | ok a => exact h1
    | error e => exact (hh e s').trans h1

theorem keeps_adapt {ε ε' σ α : Type} (f : Error ε → Error ε') (x : SpecM ε (X86.State σ) α)
    (hx : Keeps x) : Keeps (ExceptT.adapt f x) := by
  intro s
  change ((ExceptT.adapt f x) s).2.IA32_LSTAR = s.IA32_LSTAR
  rw [LinuxUserProofs.Generated.run_adapt]
  exact hx s

theorem keeps_liftExcept {ε σ α : Type} (x : Except (Error ε) α) :
    Keeps (MonadLift.monadLift x : SpecM ε (X86.State σ) α) :=
  fun _ => rfl

theorem keeps_liftExceptEmpty {ε σ α : Type} (x : Except (Error Empty) α) :
    Keeps (liftM x : SpecM ε (X86.State σ) α) :=
  fun _ => rfl

theorem keeps_ite {ε σ α : Type} (c : Prop) [Decidable c] (t e : SpecM ε (X86.State σ) α)
    (ht : c → Keeps t) (he : ¬c → Keeps e) : Keeps (if c then t else e) := by
  by_cases h : c <;> simp [h, ht, he]

theorem keeps_dite {ε σ α : Type} (c : Prop) [Decidable c]
    (t : c → SpecM ε (X86.State σ) α) (e : ¬c → SpecM ε (X86.State σ) α)
    (ht : ∀ h, Keeps (t h)) (he : ∀ h, Keeps (e h)) : Keeps (dite c t e) := by
  by_cases h : c <;> simp [h, ht, he]

theorem keeps_cond {ε σ α : Type} (b : Bool) (t e : SpecM ε (X86.State σ) α)
    (ht : Keeps t) (he : Keeps e) : Keeps (cond b t e) := by
  cases b <;> assumption

theorem keeps_forIn_list {ε σ α β : Type} (xs : List α) (init : β)
    (f : α → β → SpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, Keeps (f a b)) : Keeps (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact keeps_pure init
  | cons a tl ih =>
    rw [List.forIn_cons]
    refine keeps_bind (f a init) _ (hf a init) fun step => ?_
    cases step with
    | done b' => exact keeps_pure b'
    | yield b' => exact ih b'

theorem keeps_forIn_range {ε σ β : Type} (rg : Std.Legacy.Range) (init : β)
    (f : Nat → β → SpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, Keeps (f a b)) : Keeps (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact keeps_forIn_list _ init f hf

theorem keeps_ndrec {ε σ α : Type} {γ : Sort _} {u v : γ} (h : u = v)
    (x : SpecM ε (X86.State σ) α) (hx : Keeps x) :
    Keeps (@Eq.ndrec γ u (fun _ => SpecM ε (X86.State σ) α) x v h) := by
  cases h; exact hx

theorem keeps_of_snd_eq {ε σ α : Type} (x : SpecM ε (X86.State σ) α)
    (h : ∀ s, (x s).2 = s) : Keeps x :=
  fun s => congrArg X86.State.IA32_LSTAR (h s)

theorem keeps_ite_pos {ε σ α : Type} (c : Prop) [Decidable c] (hc : c)
    (t e : SpecM ε (X86.State σ) α) (ht : Keeps t) : Keeps (if c then t else e) := by
  simpa [hc] using ht

theorem keeps_ite_neg {ε σ α : Type} (c : Prop) [Decidable c] (hc : ¬c)
    (t e : SpecM ε (X86.State σ) α) (he : Keeps e) : Keeps (if c then t else e) := by
  simpa [hc] using he

/-! ### Monad combinator lemmas (`PartialSpecM`) -/

theorem pkeeps_pure {ε σ α : Type} (a : α) : PKeeps (pure a : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ h => by cases h; rfl

theorem pkeeps_get {ε σ : Type} : PKeeps (get : PartialSpecM ε (X86.State σ) (X86.State σ)) :=
  fun _ _ _ h => by cases h; rfl

theorem pkeeps_throw {ε σ α : Type} (e : Error ε) : PKeeps (throw e : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ h => by cases h; rfl

theorem pkeeps_modify {ε σ : Type} (f : X86.State σ → X86.State σ)
    (hf : ∀ s, (f s).IA32_LSTAR = s.IA32_LSTAR) :
    PKeeps (modify f : PartialSpecM ε (X86.State σ) Unit) :=
  fun s _ _ h => by cases h; exact hf s

theorem pkeeps_modifyGet {ε σ α : Type} (f : X86.State σ → α × X86.State σ)
    (hf : ∀ s, (f s).2.IA32_LSTAR = s.IA32_LSTAR) :
    PKeeps (modifyGet f : PartialSpecM ε (X86.State σ) α) :=
  fun s _ _ h => by cases h; exact hf s

theorem pkeeps_liftTotal {ε σ α : Type} (x : SpecM ε (X86.State σ) α) (hx : Keeps x) :
    PKeeps (liftTotal x) := by
  intro s r t h
  change some (x.run s) = some (r, t) at h
  have h1 := hx s
  cases hxr : x.run s with
  | mk rx sx =>
    rw [hxr] at h h1
    cases h
    exact h1

theorem pkeeps_liftExcept {ε σ α : Type} (x : Except (Error ε) α) :
    PKeeps (MonadLift.monadLift x : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ h => by cases h; rfl

theorem pkeeps_liftExceptEmpty {ε σ α : Type} (x : Except (Error Empty) α) :
    PKeeps (liftM x : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ h => by cases h; rfl

theorem pkeeps_liftPartialResult {ε σ α : Type} (x : PartialResult ε α) :
    PKeeps (MonadLift.monadLift x : PartialSpecM ε (X86.State σ) α) := by
  intro s r t h
  change Option.map (fun result => (result, s)) x.run = some (r, t) at h
  cases hx : x.run with
  | none => simp [hx] at h
  | some v => simp [hx] at h; cases h.2; rfl

theorem pkeeps_liftPartialResultEmpty {ε σ α : Type} (x : PartialResult Empty α) :
    PKeeps (liftM x : PartialSpecM ε (X86.State σ) α) :=
  pkeeps_liftPartialResult (ε := ε) (ExceptT.adapt Error.widen x)

theorem pkeeps_bind {ε σ α β : Type} (x : PartialSpecM ε (X86.State σ) α)
    (k : α → PartialSpecM ε (X86.State σ) β) (hx : PKeeps x) (hk : ∀ a, PKeeps (k a)) :
    PKeeps (x >>= k) := by
  intro s r t h
  change ((x >>= k) s) = some (r, t) at h
  rw [LinuxUserProofs.Generated.prun_bind] at h
  cases hxr : x s with
  | none => simp [hxr] at h
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [hxr, Option.bind_some] at h
    have h1 := hx s rx s' hxr
    cases rx with
    | error e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ h1
    | ok a =>
      exact (hk a s' r t h).trans h1

theorem pkeeps_seqRight {ε σ α β : Type} (x : PartialSpecM ε (X86.State σ) α)
    (y : Unit → PartialSpecM ε (X86.State σ) β) (hx : PKeeps x) (hy : PKeeps (y ())) :
    PKeeps (SeqRight.seqRight x y) :=
  pkeeps_bind x (fun _ => y ()) hx (fun _ => hy)

theorem pkeeps_seqLeft {ε σ α β : Type} (x : PartialSpecM ε (X86.State σ) α)
    (y : Unit → PartialSpecM ε (X86.State σ) β) (hx : PKeeps x) (hy : PKeeps (y ())) :
    PKeeps (SeqLeft.seqLeft x y) :=
  pkeeps_bind x (fun a => y () >>= fun _ => pure a) hx
    (fun a => pkeeps_bind (y ()) (fun _ => pure a) hy (fun _ => pkeeps_pure a))

theorem pkeeps_map {ε σ α β : Type} (f : α → β) (x : PartialSpecM ε (X86.State σ) α)
    (hx : PKeeps x) : PKeeps (f <$> x) := by
  intro s r t hr
  change ExceptT.map f x s = some (r, t) at hr
  simp only [ExceptT.map, ExceptT.mk, bind, StateT.bind, pure] at hr
  cases h : x s with
  | none => simp [h] at hr
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [h, Option.bind_some] at hr
    cases rx <;> (
      simp only [StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2 ▸ hx s _ s' h)

theorem pkeeps_tryCatch {ε σ α : Type} (x : PartialSpecM ε (X86.State σ) α)
    (h : Error ε → PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) (hh : ∀ e, PKeeps (h e)) :
    PKeeps (tryCatch x h) := by
  intro s r t hr
  change (tryCatch x h) s = some (r, t) at hr
  rw [LinuxUserProofs.Generated.prun_try] at hr
  cases hxr : x s with
  | none => simp [hxr] at hr
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [hxr, Option.bind_some] at hr
    have h1 := hx s rx s' hxr
    cases rx with
    | ok a =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2 ▸ h1
    | error e =>
      exact (hh e s' r t hr).trans h1

theorem pkeeps_adapt {ε ε' σ α : Type} (f : Error ε → Error ε')
    (x : PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) : PKeeps (ExceptT.adapt f x) := by
  intro s r t hr
  change (ExceptT.adapt f x) s = some (r, t) at hr
  rw [LinuxUserProofs.Generated.prun_adapt] at hr
  cases hxr : x s with
  | none => simp [hxr] at hr
  | some p =>
    simp [hxr] at hr
    exact hr.2 ▸ hx s p.1 p.2 hxr

theorem pkeeps_ite {ε σ α : Type} (c : Prop) [Decidable c]
    (t e : PartialSpecM ε (X86.State σ) α) (ht : c → PKeeps t) (he : ¬c → PKeeps e) :
    PKeeps (if c then t else e) := by
  by_cases h : c <;> simp [h, ht, he]

theorem pkeeps_dite {ε σ α : Type} (c : Prop) [Decidable c]
    (t : c → PartialSpecM ε (X86.State σ) α) (e : ¬c → PartialSpecM ε (X86.State σ) α)
    (ht : ∀ h, PKeeps (t h)) (he : ∀ h, PKeeps (e h)) : PKeeps (dite c t e) := by
  by_cases h : c <;> simp [h, ht, he]

theorem pkeeps_cond {ε σ α : Type} (b : Bool) (t e : PartialSpecM ε (X86.State σ) α)
    (ht : PKeeps t) (he : PKeeps e) : PKeeps (cond b t e) := by
  cases b <;> assumption

theorem pkeeps_forIn_list {ε σ α β : Type} (xs : List α) (init : β)
    (f : α → β → PartialSpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, PKeeps (f a b)) : PKeeps (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pkeeps_pure init
  | cons a tl ih =>
    rw [List.forIn_cons]
    refine pkeeps_bind (f a init) _ (hf a init) fun step => ?_
    cases step with
    | done b' => exact pkeeps_pure b'
    | yield b' => exact ih b'

theorem pkeeps_forIn_range {ε σ β : Type} (rg : Std.Legacy.Range) (init : β)
    (f : Nat → β → PartialSpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, PKeeps (f a b)) : PKeeps (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pkeeps_forIn_list _ init f hf

theorem pkeeps_ndrec {ε σ α : Type} {γ : Sort _} {u v : γ} (h : u = v)
    (x : PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) :
    PKeeps (@Eq.ndrec γ u (fun _ => PartialSpecM ε (X86.State σ) α) x v h) := by
  cases h; exact hx

theorem pkeeps_ite_pos {ε σ α : Type} (c : Prop) [Decidable c] (hc : c)
    (t e : PartialSpecM ε (X86.State σ) α) (ht : PKeeps t) : PKeeps (if c then t else e) := by
  simpa [hc] using ht

theorem pkeeps_ite_neg {ε σ α : Type} (c : Prop) [Decidable c] (hc : ¬c)
    (t e : PartialSpecM ε (X86.State σ) α) (he : PKeeps e) : PKeeps (if c then t else e) := by
  simpa [hc] using he

theorem bv8_all {P : BitVec 8 → Prop}
    (h : ∀ b : BitVec 8, 0 ≤ b.toNat → b.toNat < 0 + 256 → P b) (b : BitVec 8) : P b :=
  h b (Nat.zero_le _) b.isLt

theorem bv8_bisect {P : BitVec 8 → Prop} (lo half : Nat)
    (hl : ∀ b : BitVec 8, lo ≤ b.toNat → b.toNat < lo + half → P b)
    (hr : ∀ b : BitVec 8, lo + half ≤ b.toNat → b.toNat < lo + half + half → P b) :
    ∀ b : BitVec 8, lo ≤ b.toNat → b.toNat < lo + half + half → P b := by
  intro b hlo hhi
  by_cases h : b.toNat < lo + half
  · exact hl b hlo h
  · exact hr b (Nat.le_of_not_lt h) hhi

theorem bv8_leaf {P : BitVec 8 → Prop} (n : Nat) (h : P (BitVec.ofNat 8 n)) :
    ∀ b : BitVec 8, n ≤ b.toNat → b.toNat < n + 1 → P b := by
  intro b hlo hhi
  have heq : b = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    have hbn : b.toNat = n := by omega
    have hlt : n < 256 := by have := b.isLt; omega
    rw [hbn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [heq]
  exact h

/-! ### Fixpoint admissibility -/

section Loops
open Lean.Order

private theorem flat_cases {T : Type} {x y : Option T} (h : x ⊑ y) : x = none ∨ x = y := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

private theorem admissible_pkeeps {ε σ α β : Type} :
    admissible (fun (f : β → PartialSpecM ε (X86.State σ) α) => ∀ b, PKeeps (f b)) := by
  intro c hc hall b s r t hrun
  let sup := CCPO.csup hc
  have below : ∀ g, c g → ∀ b' st, g b' st ⊑ sup b' st := fun g hg b' st => le_csup hc hg b' st
  have hsup : sup b s = some (r, t) := hrun
  have witness : ∃ g, c g ∧ g b s = some (r, t) := by
    apply Classical.byContradiction
    intro none_
    have nonesome : ∀ g, c g → g b s = none := by
      intro g hg
      rcases flat_cases (below g hg b s) with h | h
      · exact h
      · exact False.elim (none_ ⟨g, hg, h.trans hsup⟩)
    open Classical in
    let sup' : β → PartialSpecM ε (X86.State σ) α :=
      fun b' st' => if b' = b ∧ st' = s then none else sup b' st'
    have ub : sup ⊑ sup' := by
      apply csup_le hc
      intro g hg b' st'
      by_cases hj : b' = b ∧ st' = s
      · obtain ⟨rfl, rfl⟩ := hj
        have hgn : g b' st' = none := nonesome g hg
        show g b' st' ⊑ (if b' = b' ∧ st' = st' then none else sup b' st')
        simp only [hgn, and_self, ite_true]
        exact FlatOrder.rel.bot
      · show g b' st' ⊑ (if b' = b ∧ st' = s then none else sup b' st')
        simp only [hj, ite_false]
        exact below g hg b' st'
    have hbad := ub b s
    change sup b s ⊑ (if b = b ∧ s = s then none else sup b s) at hbad
    simp only [and_self, ite_true, hsup] at hbad
    cases hbad
  obtain ⟨g, hg, hgb⟩ := witness
  exact hall g hg b s r t hgb

theorem admissible_pkeeps3 {ε σ α β₁ β₂ β₃ : Type} :
    admissible (fun (f : β₁ → β₂ → β₃ → PartialSpecM ε (X86.State σ) α) =>
      ∀ b₁ b₂ b₃, PKeeps (f b₁ b₂ b₃)) := by
  intro c hc hall b₁ b₂ b₃ s r t hrun
  let sup := CCPO.csup hc
  have below : ∀ g, c g → ∀ x₁ x₂ x₃ st, g x₁ x₂ x₃ st ⊑ sup x₁ x₂ x₃ st :=
    fun g hg x₁ x₂ x₃ st => le_csup hc hg x₁ x₂ x₃ st
  have hsup : sup b₁ b₂ b₃ s = some (r, t) := hrun
  have witness : ∃ g, c g ∧ g b₁ b₂ b₃ s = some (r, t) := by
    apply Classical.byContradiction
    intro none_
    have nonesome : ∀ g, c g → g b₁ b₂ b₃ s = none := by
      intro g hg
      rcases flat_cases (below g hg b₁ b₂ b₃ s) with h | h
      · exact h
      · exact False.elim (none_ ⟨g, hg, h.trans hsup⟩)
    open Classical in
    let sup' : β₁ → β₂ → β₃ → PartialSpecM ε (X86.State σ) α :=
      fun x₁ x₂ x₃ st' => if x₁ = b₁ ∧ x₂ = b₂ ∧ x₃ = b₃ ∧ st' = s then none else sup x₁ x₂ x₃ st'
    have ub : sup ⊑ sup' := by
      apply csup_le hc
      intro g hg x₁ x₂ x₃ st'
      by_cases hj : x₁ = b₁ ∧ x₂ = b₂ ∧ x₃ = b₃ ∧ st' = s
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hj
        have hgn : g x₁ x₂ x₃ st' = none := nonesome g hg
        show g x₁ x₂ x₃ st' ⊑
          (if x₁ = x₁ ∧ x₂ = x₂ ∧ x₃ = x₃ ∧ st' = st' then none else sup x₁ x₂ x₃ st')
        simp only [hgn, and_self, ite_true]
        exact FlatOrder.rel.bot
      · show g x₁ x₂ x₃ st' ⊑
          (if x₁ = b₁ ∧ x₂ = b₂ ∧ x₃ = b₃ ∧ st' = s then none else sup x₁ x₂ x₃ st')
        simp only [hj, ite_false]
        exact below g hg x₁ x₂ x₃ st'
    have hbad := ub b₁ b₂ b₃ s
    change sup b₁ b₂ b₃ s ⊑
      (if b₁ = b₁ ∧ b₂ = b₂ ∧ b₃ = b₃ ∧ s = s then none else sup b₁ b₂ b₃ s) at hbad
    simp only [and_self, ite_true, hsup] at hbad
    cases hbad
  obtain ⟨g, hg, hgb⟩ := witness
  exact hall g hg b₁ b₂ b₃ s r t hgb

end Loops

theorem pkeeps_forIn_partialLoop {ε σ β : Type} (init : β)
    (body : Unit → β → PartialSpecM ε (X86.State σ) (ForInStep β))
    (hbody : ∀ u b, PKeeps (body u b)) :
    PKeeps (PartialLoop.forIn init body) := by
  refine PartialLoop.forIn.fixpoint_induct body (fun f => ∀ b, PKeeps (f b)) admissible_pkeeps ?_ init
  intro f ih b
  refine pkeeps_bind (body () b) _ (hbody () b) fun step => ?_
  cases step with
  | done v => exact pkeeps_pure v
  | yield v => exact ih v

/-! ### Base lemmas for runtime primitives and platform bindings -/

theorem keeps_UNSPECIFIED {ε σ : Type} {size : Int} :
    Keeps (@X86.UNSPECIFIED σ ε size) := by
  intro s
  show (ExceptT.run (@X86.UNSPECIFIED σ ε size) s).2.IA32_LSTAR = s.IA32_LSTAR
  rw [X86Proofs.unspecified_run]
  split <;> rfl

private theorem keeps_cr4_smep {σ : Type} : Keeps (CR4.SMEP (σ := σ)) := by
  unfold CR4.SMEP
  exact keeps_bind _ _ keeps_get fun _ => keeps_pure _

private theorem keeps_cr4_pae {σ : Type} : Keeps (CR4.PAE (σ := σ)) := by
  unfold CR4.PAE
  exact keeps_bind _ _ keeps_get fun _ => keeps_pure _

private theorem keeps_bits_zero {ε σ : Type} (n : Int) :
    Keeps (Std.Bits.Zero n : SpecM ε (X86.State σ) (Bits n)) := by
  unfold Std.Bits.Zero zeroBits X86.Runtime.assert
  exact keeps_bind _ _ (keeps_ite _ _ _ (fun _ => keeps_pure _) (fun _ => keeps_throw _))
    fun _ => keeps_pure _

private theorem keeps_calculate_pf_err {σ : Type} (lin : Address_Translation) (mode : Memory_Access_Type) (np : Bool) :
    Keeps (Calculate_Page_Fault_Error_Code (σ := σ) lin mode np) := by
  unfold Calculate_Page_Fault_Error_Code
  refine keeps_bind _ _ (keeps_bits_zero 32) fun _ => ?_
  refine keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => ?_
  refine keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => ?_
  refine keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => ?_
  refine keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => ?_
  refine keeps_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine keeps_bind _ _ keeps_cr4_smep fun _ => ?_
    refine keeps_bind _ _ keeps_cr4_pae fun _ => ?_
    refine keeps_bind _ _ keeps_get fun _ => ?_
    refine keeps_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_pure _
    · exact keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
        keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_pure _
  · exact keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
      keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
      keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ =>
      keeps_bind _ _ (keeps_liftExceptEmpty _) fun _ => keeps_pure _

private theorem keeps_platform_pageFault {α : Type} (lin : Address_Translation) (mode : Memory_Access_Type) (np : Bool) :
    Keeps (Platform.pageFault (α := α) lin mode np) := by
  unfold Platform.pageFault
  exact keeps_bind _ _ (keeps_calculate_pf_err lin mode np) fun _ => keeps_liftExcept _

private theorem keeps_platform_fragment (lin : Address_Translation) (mode : Memory_Access_Type) (pf : Bool) :
    Keeps (Platform.fragment lin mode pf) := by
  unfold Platform.fragment
  refine keeps_bind _ _ keeps_get fun state => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  dsimp only
  cases state.external.currentSpace? with
  | none => exact keeps_throw _
  | some space =>
    dsimp only
    cases space.mappingAt? lin.linear_address.toNat with
    | none => exact keeps_platform_pageFault _ _ _
    | some mapping =>
      dsimp only
      refine keeps_ite _ _ _ (fun _ => keeps_platform_pageFault _ _ _)
        (fun _ => keeps_pure _)

theorem keeps_platform_translate (pf : Bool) (lin : Address_Translation) (mode : Memory_Access_Type) :
    Keeps (Platform.translate lin mode pf) := by
  unfold Platform.translate
  refine keeps_bind _ _ keeps_get fun state => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_pure _) fun _ => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  refine keeps_ite _ _ _
    (fun _ => keeps_bind _ _ (keeps_platform_fragment _ _ _) fun _ => keeps_pure _)
    (fun _ => keeps_bind _ _ (keeps_platform_fragment _ _ _) fun _ =>
      keeps_bind _ _ (keeps_platform_fragment _ _ _) fun _ => keeps_pure _)

private theorem run_get_state {ε σ : Type} (s : X86.State σ) :
    (get : SpecM ε (X86.State σ) (X86.State σ)) s = (.ok s, s) := rfl

private theorem run_pure_state {ε σ α : Type} (a : α) (s : X86.State σ) :
    (pure a : SpecM ε (X86.State σ) α) s = (.ok a, s) := rfl

private theorem run_throw_state {ε σ α : Type} (e : Error ε) (s : X86.State σ) :
    (throw e : SpecM ε (X86.State σ) α) s = (.error e, s) := rfl

private theorem currentMode_run {σ : Type} (s : X86.State σ) :
    ((Current_Mode (σ := σ)) s).2 = s := by
  unfold Current_Mode CR0.PE RFLAGS.VM
  simp only [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
  split
  · rfl
  · simp only [LinuxUserProofs.Generated.run_bind, run_get_state]
    split
    · rfl
    · simp only [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
      split <;> rfl

private theorem keeps_flagsToSave {σ : Type} (ev : Vectored_Event_Type) (vec : Int) :
    Keeps (Flags_To_Save_On_Exception (σ := σ) ev vec) := by
  apply keeps_of_snd_eq
  intro s
  unfold Flags_To_Save_On_Exception X86.Runtime.assert Std.External_Failure X86.Runtime.externalFailure
  rw [LinuxUserProofs.Generated.run_bind]
  by_cases h : inRange vec 0 255 = true
  · simp only [h, ↓reduceIte, run_pure_state]
    cases ev with
    | External_Interrupt | Non_Maskable_Interrupt =>
      simp only [LinuxUserProofs.Generated.run_bind, run_get_state]
      cases s.Repeat_String_Operation <;>
        simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
    | Software_Interrupt_INTn | Privileged_Software_Exception_INT1 | Software_Exception_INT3_Or_INTO =>
      simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
    | Other_Event =>
      simp [run_throw_state]
    | Hardware_Exception =>
      split
      · simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
      · split
        · simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
        · split
          · simp only [LinuxUserProofs.Generated.run_bind, run_get_state]
            cases s.Execution_Debug_Cause with
            | Debug_General_Detect | Debug_Instruction_Breakpoint =>
              simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
            | Debug_Trap =>
              simp only [LinuxUserProofs.Generated.run_bind, run_get_state]
              cases s.Repeat_String_Operation <;>
                simp [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
            | Debug_No_Exception =>
              simp [run_throw_state]
          · simp [run_throw_state]
  · simp [h, run_throw_state]

private theorem keeps_shouldPushErr {σ : Type} (ev : Vectored_Event_Type) (vec : Int) :
    Keeps (Should_Push_Error_Code (σ := σ) ev vec) := by
  apply keeps_of_snd_eq
  intro s
  unfold Should_Push_Error_Code X86.Runtime.assert
  rw [LinuxUserProofs.Generated.run_bind]
  by_cases h : inRange vec 0 255 = true
  · simp only [h, ↓reduceIte, run_pure_state]
    rw [LinuxUserProofs.Generated.run_bind]
    have hcm := currentMode_run s
    cases hc : (Current_Mode (σ := σ)) s with
    | mk r s1 =>
      rw [hc] at hcm
      dsimp only at hcm
      subst s1
      cases r with
      | error e => rfl
      | ok m =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  · simp [h, run_throw_state]

theorem keeps_platform_deliver (ev : Vectored_Event_Type) (vec : Int) (err : Bits 32) (ip : Bits 64) :
    Keeps (Platform.deliver ev vec err ip) := by
  unfold Platform.deliver X86.Runtime.assert
  refine keeps_bind _ _ (keeps_ite _ _ _ (fun _ => keeps_pure _) (fun _ => keeps_throw _)) fun _ => ?_
  refine keeps_bind _ _ keeps_get fun cpu => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  refine keeps_ite _ _ _ (fun _ => keeps_throw _) fun _ => ?_
  dsimp only
  cases cpu.external.current with
  | none => exact keeps_throw _
  | some tid =>
    dsimp only
    cases cpu.external.task? tid with
    | none => exact keeps_throw _
    | some task =>
      dsimp only
      cases task.phase with
      | user =>
        dsimp only
        refine keeps_bind _ _ (keeps_flagsToSave ev vec) fun flags => ?_
        refine keeps_bind _ _ (keeps_shouldPushErr ev vec) fun hasCode => ?_
        exact keeps_modify _ (fun _ => rfl)
      | _ => exact keeps_throw _

end ProvableZdr.Gate.Proof.Census.KeepsLstar
