import LinuxUserProofs.Generated.Hooks
import LinuxUserProofs.Generated.Manual

/-!
# Trap frames of generated computations

For `TrapRetryUser`: a predicate `E` of the external state marks the current task as trapped.
A processor keeps no pending event and is in user mode whenever its task is trapped; the user
flag records that the task is *not* trapped. Only an event delivery traps a task: its law may
lose the flag (`t.user`) and keeps the processor in user mode. An update leaves the external
state alone and keeps no pending event; one that changes the privilege level needs the flag
(`modify_cpl_rel`). A read sees no pending event (`fixEv`).

Unlike the other frames, a failure keeps the flags its computation establishes: a failing
computation traps the task only through a delivery, which its flags record. So a `try` keeps the
flag unless its body or handler may trap (`tryFlags`). The rules otherwise have the names and
hypotheses of `XFrameRules.lean`.
-/

namespace LinuxUserProofs.Generated.Trap

open X86 X86.Runtime LinuxUserProofs.Generated

variable {σ ε α β : Type}

/-- What a processor satisfies: no pending event, user mode while the task is trapped, and with
the user flag the task is not trapped. -/
def Inv (E : σ → Prop) (F : Flags) (a : X86.State σ) : Prop :=
  (a.Current_Event = .No_Event ∧ (E a.external → a.CPL = 3)) ∧ (F.user = true → ¬ E a.external)

theorem Inv.of_user {E : σ → Prop} {F G : Flags} {a : X86.State σ} (h : Inv E F a)
    (hu : G.user = true → F.user = true) : Inv E G a :=
  ⟨h.1, fun g => h.2 (hu g)⟩

theorem Inv.mono {E : σ → Prop} {F G : Flags} {a : X86.State σ} (h : Inv E F a) (le : Flags.le G F) :
    Inv E G a :=
  h.of_user le.2.2

theorem union_user {F t : Flags} (h : (F.union t).user = true) : F.user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.union] at h ⊢; revert h; cases c <;> cases f <;> simp

theorem seq_user {F t1 t2 : Flags} (h : (F.union (t1.seq t2)).user = true) :
    (F.union t1).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t1; obtain ⟨g, h', i⟩ := t2
  simp only [Flags.union, Flags.seq] at h ⊢; revert h; cases c <;> cases f <;> cases i <;> simp

/-- What a `try` establishes: the body's and the handler's flags, either of which may trap. -/
def tryFlags (s t : Flags) : Flags := ⟨s.nip && t.nip, s.cr2 && t.cr2, s.user || t.user⟩

/-- A total computation keeps the trap invariant, with the flags it establishes, whether it
succeeds or fails. -/
def SRel (E : σ → Prop) (r t : Flags) (x : M ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a → Inv E (F.union t) (x a).2

def POut (E : σ → Prop) (G : Flags) : Option (Except (Error ε) α × X86.State σ) → Prop
  | none => True
  | some p => Inv E G p.2

theorem POut.of_user {E : σ → Prop} {G G' : Flags} {u : Option (Except (Error ε) α × X86.State σ)}
    (h : POut E G u) (hg : G'.user = true → G.user = true) : POut E G' u := by
  cases u with
  | none => trivial
  | some p => exact Inv.of_user h hg

/-- A computation that may diverge keeps the trap invariant when it returns. -/
def PRel (E : σ → Prop) (r t : Flags) (x : PM ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a → POut E (F.union t) (x a)

variable {E : σ → Prop}

theorem weak_user {F t t' : Flags} (ht : Flags.weakerb t' t = true) :
    (F.union t').user = true → (F.union t).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t; obtain ⟨g, h, i⟩ := t'
  simp only [Flags.union, Flags.weakerb] at ht ⊢; revert ht; cases c <;> cases f <;> cases i <;> simp

theorem SRel.weaken {r r' t t' : Flags} {x : M ε σ α} (h : SRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : SRel E r' t' x := by
  intro F a le inv
  exact (h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv).of_user (weak_user ht)

theorem PRel.weaken {r r' t t' : Flags} {x : PM ε σ α} (h : PRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : PRel E r' t' x := by
  intro F a le inv
  exact (h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv).of_user (weak_user ht)

theorem const_rel2 {x : M ε σ α} (h : ∀ a b, x a = ((x b).1, a)) :
    SRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a a]
  exact inv.of_user union_user

theorem err_rel {x : M ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = (.error e, a)) :
    SRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact inv.of_user union_user

theorem perr_rel {x : PM ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = some (.error e, a)) :
    PRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact inv.of_user union_user

theorem ndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (@Eq.ndrec γ u (fun _ => M ε σ α) x v h) := by
  cases h; exact hx

theorem pndrec_rel {γ : Sort _} {u v : γ} (h : u = v) {r t : Flags} {x : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (@Eq.ndrec γ u (fun _ => PM ε σ α) x v h) := by
  cases h; exact hx

theorem bind_rel {r1 r2 r t1 t2 : Flags} {x : M ε σ α} {k : α → M ε σ β}
    (hx : SRel E r1 t1 x) (hk : ∀ v, SRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    SRel E r (t1.seq t2) (x >>= k) := by
  intro F a le inv
  have post := hx F a (Flags.le_trans (Flags.le_of_leb h1) le) inv
  rw [run_bind]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  cases ra with
  | error e => exact post.of_user seq_user
  | ok v =>
    have post' := hk v (F.union t1) a' (Flags.need h2 le) post
    rw [← Flags.union_seq]
    exact post'

theorem pbind_rel {r1 r2 r t1 t2 : Flags} {x : PM ε σ α} {k : α → PM ε σ β}
    (hx : PRel E r1 t1 x) (hk : ∀ v, PRel E r2 t2 (k v))
    (h1 : Flags.leb r1 r = true) (h2 : Flags.needb r r2 t1 = true) :
    PRel E r (t1.seq t2) (x >>= k) := by
  intro F a le inv
  have out := hx F a (Flags.le_trans (Flags.le_of_leb h1) le) inv
  rw [prun_bind]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | error e => exact Inv.of_user out seq_user
  | ok v =>
    simp only [Option.bind]
    have out' := hk v (F.union t1) a' (Flags.need h2 le) out
    rw [← Flags.union_seq]
    exact out'

theorem try_user {F t1 t2 : Flags} (h : (F.union (tryFlags t1 t2)).user = true) :
    ((F.union t1).union t2).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t1; obtain ⟨g, h', i⟩ := t2
  simp only [Flags.union, tryFlags] at h ⊢; revert h; cases c <;> cases f <;> cases i <;> simp

theorem try_left {F t1 t2 : Flags} (h : (F.union (tryFlags t1 t2)).user = true) :
    (F.union t1).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t1; obtain ⟨g, h', i⟩ := t2
  simp only [Flags.union, tryFlags] at h ⊢; revert h; cases c <;> cases f <;> cases i <;> simp

theorem try_need {r1 r2 F t1 : Flags} (h1 : Flags.leb r2 r1.err = true) (le : Flags.le r1 F) :
    Flags.le r2 (F.union t1) := by
  have l2 := Flags.le_of_leb h1
  obtain ⟨a, b, c⟩ := r2; obtain ⟨d, e, f⟩ := r1; obtain ⟨g, h, i⟩ := F; obtain ⟨j, k, l⟩ := t1
  simp only [Flags.le, Flags.err, Flags.union] at l2 le ⊢
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp [le.1 (l2.1 x)]
  · simp [le.2.1 (l2.2.1 x)]
  · exact absurd (l2.2.2 x) (by simp)

theorem tryCatch_rel {r1 r2 t1 t2 : Flags} {x : M ε σ α}
    {h : Error ε → M ε σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ e, SRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    SRel E r1 (tryFlags t1 t2) (tryCatch x h) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_try]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  cases ra with
  | ok v => exact post.of_user try_left
  | error e => exact (hh e (F.union t1) a' (try_need h1 le) post).of_user try_user

theorem ptryCatch_rel {r1 r2 t1 t2 : Flags} {x : PM ε σ α}
    {h : Error ε → PM ε σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ e, PRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    PRel E r1 (tryFlags t1 t2) (tryCatch x h) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | ok v => exact Inv.of_user out try_left
  | error e =>
    simp only [Option.bind]
    exact (hh e (F.union t1) a' (try_need h1 le) out).of_user try_user

/-- A processor read in the frame: it has no pending event. -/
def fixEv (a : X86.State σ) : X86.State σ := { a with Current_Event := .No_Event }

theorem fixEv_eq (a : X86.State σ) (h : a.Current_Event = .No_Event) : fixEv a = a := by
  cases a; simp only [fixEv] at h ⊢; rw [h]

/-- A read of the processor: it sees no pending event. -/
theorem get_bind {r t : Flags} {k : X86.State σ → M ε σ β}
    (hk : ∀ a, SRel E r t (k (fixEv a))) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : M ε σ (X86.State σ)) >>= k) a = k a a := by rw [run_bind]; rfl
  rw [run]
  have e : k a = k (fixEv a) := by rw [fixEv_eq a inv.1.1]
  rw [e]
  exact hk a F a le inv

theorem pget_bind {r t : Flags} {k : X86.State σ → PM ε σ β}
    (hk : ∀ a, PRel E r t (k (fixEv a))) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : PM ε σ (X86.State σ)) >>= k) a = k a a := by rw [prun_bind]; rfl
  rw [run]
  have e : k a = k (fixEv a) := by rw [fixEv_eq a inv.1.1]
  rw [e]
  exact hk a F a le inv

/-- An update that leaves the external state and the privilege level alone and keeps no pending
event. -/
theorem modify_rel {f : X86.State σ → X86.State σ} (wn wc : Bool)
    (he : ∀ a, (f a).external = a.external)
    (hev : ∀ a, a.Current_Event = .No_Event → (f a).Current_Event = .No_Event)
    (hcpl : ∀ a, (f a).CPL = a.CPL) :
    SRel E Flags.none ⟨wn, wc, false⟩ (modify f : M ε σ PUnit) := by
  intro F a _ inv
  have run : (modify f : M ε σ PUnit) a = (.ok ⟨⟩, f a) := rfl
  rw [run]
  refine ⟨⟨hev a inv.1.1, fun ht => ?_⟩, fun u => ?_⟩
  · rw [hcpl a]
    exact inv.1.2 (by rw [← he a]; exact ht)
  · rw [he a]
    exact inv.2 (union_user u)

theorem pmodify_rel {f : X86.State σ → X86.State σ} (wn wc : Bool)
    (he : ∀ a, (f a).external = a.external)
    (hev : ∀ a, a.Current_Event = .No_Event → (f a).Current_Event = .No_Event)
    (hcpl : ∀ a, (f a).CPL = a.CPL) :
    PRel E Flags.none ⟨wn, wc, false⟩ (modify f : PM ε σ PUnit) := by
  intro F a le inv
  exact (modify_rel (E := E) (ε := ε) wn wc he hev hcpl) F a le inv

/-- An update that may change the privilege level: the task must not be trapped. -/
theorem modify_cpl_rel {f : X86.State σ → X86.State σ} (wn wc : Bool)
    (he : ∀ a, (f a).external = a.external)
    (hev : ∀ a, a.Current_Event = .No_Event → (f a).Current_Event = .No_Event) :
    SRel E ⟨false, false, true⟩ ⟨wn, wc, false⟩ (modify f : M ε σ PUnit) := by
  intro F a le inv
  have run : (modify f : M ε σ PUnit) a = (.ok ⟨⟩, f a) := rfl
  rw [run]
  have nt : ¬ E a.external := inv.2 (le.2.2 rfl)
  refine ⟨⟨hev a inv.1.1, fun ht => absurd (by rw [← he a]; exact ht) nt⟩, fun u => ?_⟩
  rw [he a]
  exact inv.2 (union_user u)

theorem pmodify_cpl_rel {f : X86.State σ → X86.State σ} (wn wc : Bool)
    (he : ∀ a, (f a).external = a.external)
    (hev : ∀ a, a.Current_Event = .No_Event → (f a).Current_Event = .No_Event) :
    PRel E ⟨false, false, true⟩ ⟨wn, wc, false⟩ (modify f : PM ε σ PUnit) := by
  intro F a le inv
  exact (modify_cpl_rel (E := E) (ε := ε) wn wc he hev) F a le inv

theorem ite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem pite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem dite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → M ε σ α}
    {y : ¬ c → M ε σ α} (hx : ∀ h, SRel E r t (x h)) (hy : ∀ h, SRel E r t (y h)) :
    SRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem pdite_rel {c : Prop} [inst : Decidable c] {r t : Flags} {x : c → PM ε σ α}
    {y : ¬ c → PM ε σ α} (hx : ∀ h, PRel E r t (x h)) (hy : ∀ h, PRel E r t (y h)) :
    PRel E r t (dite c x y) := by
  split
  · exact hx _
  · exact hy _

theorem ite_pos_rel {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : M ε σ α}
    (hx : SRel E r t x) : SRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem ite_neg_rel {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : M ε σ α}
    (hy : SRel E r t y) : SRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

theorem pite_pos_rel {c : Prop} [inst : Decidable c] (hc : c) {r t : Flags} {x y : PM ε σ α}
    (hx : PRel E r t x) : PRel E r t (if c then x else y) := by
  rw [ite_eq_left hc]; exact hx

theorem pite_neg_rel {c : Prop} [inst : Decidable c] (hc : ¬ c) {r t : Flags} {x y : PM ε σ α}
    (hy : PRel E r t y) : PRel E r t (if c then x else y) := by
  rw [ite_eq_right hc]; exact hy

theorem adapt_rel {ε' : Type} {r t : Flags} {x : M ε σ α} (f : Error ε → Error ε')
    (hx : SRel E r t x) : SRel E r t (ExceptT.adapt f x : M ε' σ α) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_adapt]
  rcases hxa : x a with ⟨ra, a'⟩
  rw [hxa] at post
  cases ra <;> exact post

theorem padapt_rel {ε' : Type} {r t : Flags} {x : PM ε σ α} (f : Error ε → Error ε')
    (hx : PRel E r t x) : PRel E r t (ExceptT.adapt f x : PM ε' σ α) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_adapt]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra <;> exact out

theorem pconst_rel2 {x : PM ε σ α} (h : ∀ a b, x a = (x b).map (fun p => (p.1, a))) :
    PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a a]
  rcases x a with _ | ⟨r, c⟩
  · trivial
  · exact inv.of_user union_user

theorem pconst_rel3 {x : PM ε σ α} (o : Option (Except (Error ε) α))
    (h : ∀ a, x a = o.map (fun r => (r, a))) : PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a]
  rcases o with _ | r
  · trivial
  · exact inv.of_user union_user

theorem liftTotal_rel {r t : Flags} {x : M ε σ α} (hx : SRel E r t x) :
    PRel E r t (liftTotal x) := by
  intro F a le inv
  exact hx F a le inv

theorem loop_user {F t : Flags} (h : (F.union t.loop).user = true) : (F.union t).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.union, Flags.loop] at h ⊢; exact h

theorem loop_step_user {F t : Flags} (h : (F.union t.loop).user = true) :
    ((F.union t).union t.loop).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.union, Flags.loop] at h ⊢; revert h; cases c <;> cases f <;> simp

theorem forIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact inv.of_user union_user
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, run_bind]
    have post := hf x init F a le inv
    rcases ha : f x init a with ⟨ra, a'⟩
    rw [ha] at post
    cases ra with
    | error e => exact post.of_user loop_user
    | ok step =>
      cases step with
      | done v => exact post.of_user loop_user
      | yield v =>
        exact (ih v (F.union t) a' (Flags.need hn le) post).of_user loop_step_user

theorem pforIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact Inv.of_user inv union_user
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, prun_bind]
    have out := hf x init F a le inv
    rcases ha : f x init a with _ | ⟨ra, a'⟩
    · trivial
    rw [ha] at out
    cases ra with
    | error e => exact Inv.of_user out loop_user
    | ok step =>
      simp only [Option.bind]
      cases step with
      | done v => exact Inv.of_user out loop_user
      | yield v =>
        exact (ih v (F.union t) a' (Flags.need hn le) out).of_user loop_step_user

theorem forIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_rel _ init hf hn

theorem pforIn_range_rel {r t : Flags} (rg : Std.Legacy.Range) (init : β)
    {f : Nat → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pforIn_rel _ init hf hn

/-! ## Fixpoints -/

section Loops
open Lean.Order

private theorem flat_cases {T : Type} {x y : Option T} (h : x ⊑ y) : x = none ∨ x = y := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

/-- A predicate on one value of a partial computation that holds of divergence is admissible. -/
theorem admissible_one {γ : Type} (i : γ) (a : X86.State σ)
    (Q : Option (Except (Error ε) β × X86.State σ) → Prop) (h0 : Q none) :
    admissible (fun g : γ → PM ε σ β => Q (g i a)) := by
  intro c hc hall
  let s := CCPO.csup hc
  have below : ∀ g, c g → ∀ j st, g j st ⊑ s j st := fun g hg j st => le_csup hc hg j st
  show Q (s i a)
  cases hsa : s i a with
  | none => exact h0
  | some p =>
    apply Classical.byContradiction
    intro bad
    have nonesome : ∀ g, c g → g i a = none := by
      intro g hg
      rcases flat_cases (below g hg i a) with h | h
      · exact h
      · exfalso
        have this : Q (g i a) := hall g hg
        rw [h, hsa] at this
        exact bad this
    open Classical in
    let s' : γ → PM ε σ β := fun j st' => if j = i ∧ st' = a then none else s j st'
    have ub : s ⊑ s' := by
      apply csup_le hc
      intro g hg j st'
      by_cases hj : j = i ∧ st' = a
      · obtain ⟨rfl, rfl⟩ := hj
        have : g j st' = none := nonesome g hg
        show g j st' ⊑ (if j = j ∧ st' = st' then none else s j st')
        simp only [this, and_self, ite_true]
        exact FlatOrder.rel.bot
      · show g j st' ⊑ (if j = i ∧ st' = a then none else s j st')
        simp only [hj, ite_false]
        exact below g hg j st'
    have := ub i a
    change s i a ⊑ (if i = i ∧ a = a then none else s i a) at this
    simp only [and_self, ite_true, hsa] at this
    cases this

theorem ploop_rel {r t : Flags} (init : β) {body : Unit → β → PM ε σ (ForInStep β)}
    (hb : ∀ b, PRel E r t (body () b)) (hn : Flags.needb r r t = true) :
    PRel E r t.loop (X86.Runtime.PartialLoop.forIn init body) := by
  have adm : admissible (fun g : β → PM ε σ β => ∀ i, PRel E r t.loop (g i)) := by
    apply admissible_pi; intro i
    apply admissible_pi; intro F
    apply admissible_pi; intro a
    apply admissible_pi; intro _
    apply admissible_pi; intro _
    exact admissible_one (Q := POut E (F.union t.loop)) i a trivial
  refine X86.Runtime.PartialLoop.forIn.fixpoint_induct body
    (fun g => ∀ i, PRel E r t.loop (g i)) adm ?_ init
  intro g ih i
  intro F a le inv
  have out := hb i F a le inv
  dsimp only
  rw [prun_bind]
  rcases ha : body () i a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | error e => exact Inv.of_user out loop_user
  | ok step =>
    simp only [Option.bind]
    cases step with
    | done v => exact Inv.of_user out loop_user
    | yield v =>
      exact (ih v (F.union t) a' (Flags.need hn le) out).of_user loop_step_user

theorem admissible_rel3 {γ1 γ2 γ3 : Type} {r t : Flags} :
    admissible (fun g : γ1 → γ2 → γ3 → PM ε σ β => ∀ x y z, PRel E r t (g x y z)) := by
  apply admissible_pi; intro x
  apply admissible_pi; intro y
  apply admissible_pi; intro z
  apply admissible_pi; intro F
  apply admissible_pi; intro a
  apply admissible_pi; intro _
  apply admissible_pi; intro _
  exact admissible_apply (β := fun _ : γ1 => γ2 → γ3 → PM ε σ β)
    (fun _ (h : γ2 → γ3 → PM ε σ β) => POut E (F.union t) (h y z a)) x
    (admissible_apply (β := fun _ : γ2 => γ3 → PM ε σ β)
      (fun _ (h : γ3 → PM ε σ β) => POut E (F.union t) (h z a)) y
      (admissible_one (Q := POut E (F.union t)) z a trivial))

end Loops

end LinuxUserProofs.Generated.Trap
