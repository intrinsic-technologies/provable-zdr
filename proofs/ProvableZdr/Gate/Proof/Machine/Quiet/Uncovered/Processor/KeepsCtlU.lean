import Lean
import LinuxUser.Attempt
import LinuxUserProofs.Generated.Rules
import LinuxUserProofs.Step.MemoryModel
import LinuxUserProofs.Step.Engine
import X86Proofs.Core.Runtime
import X86Proofs.Step.PrefixScan
import ProvableZdr.Gate.CryptoBridge.Sites

/-! # The processor's controls across user-mode x86 steps (LCR, engine premise)

The view includes CPL and the fields of processor readiness and syscall setup.
The guard pins CPL, CR0 and EFER.LMA to their Linux user values. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsCtlU

open X86 X86.Runtime X86.Helpers X86.Machine
open LinuxUser LinuxUser.Machine LinuxUserProofs

/-- The fields read by `VM.ProcessorReady` and `VM.SyscallSetup`. -/
structure CtlUView where
  efer : EFER_Inputs
  cr0 : CR0_Type
  cr4 : CR4_Type
  dr7 : DR7_Inputs
  vmx : VMX_Operation_Type
  smm : Bool
  currentEvent : Asynchronous_Event_Type
  aet : AET_EVENT_CTRL_Inputs
  thread : Thread_Status_Type
  msr : Bool
  xcr0 : XCR0_Type
  pat : Bits 64
  mtrrDefType : Bits 64
  mtrrFixed : Runtime.Array 11 (Bits 64)
  mtrrBase : Runtime.Array 256 (Bits 64)
  mtrrMask : Runtime.Array 256 (Bits 64)
  smrrBase : Bits 64
  smrrMask : Bits 64
  lstar : Bits 64
  cpl : Int

/-- Extract the view from an x86 state. -/
@[reducible] def ctlUView {σ : Type} (s : X86.State σ) : CtlUView :=
  ⟨s.IA32_EFER, s.CR0, s.CR4, s.DR7, s.VMX_Operation_Mode, s.«SMM::In_SMM», s.Current_Event,
   s.AET_EVENT_CTRL, s.Thread_Status, s.«MSRLIST::In_Process», s.XCR0, s.IA32_PAT,
   s.IA32_MTRR_DEF_TYPE, s.MTRR_Fixed, s.MTRR_Base, s.MTRR_Mask,
   s.IA32_SMRR_PHYSBASE, s.IA32_SMRR_PHYSMASK, s.IA32_LSTAR, s.CPL⟩

/-- User mode as Linux runs it: CPL 3, Linux's CR0, long mode active (all three are view fields). -/
def UserMode {σ : Type} (s : X86.State σ) : Prop :=
  s.CPL = 3 ∧ s.CR0 = 0x80050033 ∧ s.IA32_EFER.LMA = 1

/-- The result does not end execution. -/
def NotEnded {ε α : Type} (r : Except (Error ε) α) : Prop :=
  ∀ b, r ≠ .error (.executionEnded b)

theorem notEnded_ok {ε α : Type} (a : α) : NotEnded (.ok a : Except (Error ε) α) :=
  fun _ h => nomatch h

/-- A `SpecM` action preserves `ctlUView` whenever `DR7.GD = 0` and it does not end execution. -/
def Keeps {ε σ α : Type} (m : SpecM ε (X86.State σ) α) : Prop :=
  ∀ s, s.DR7.GD = 0 → UserMode s → NotEnded (m.run s).1 → ctlUView (m.run s).2 = ctlUView s

/-- A `PartialSpecM` action preserves `ctlUView` whenever it terminates without ending execution
and `DR7.GD = 0`. -/
def PKeeps {ε σ α : Type} (m : PartialSpecM ε (X86.State σ) α) : Prop :=
  ∀ s r t, s.DR7.GD = 0 → UserMode s → m.run s = some (r, t) → NotEnded r → ctlUView t = ctlUView s

theorem dr7_gd_of_ctlUView {σ : Type} {s t : X86.State σ} (h : ctlUView t = ctlUView s)
    (hgd : s.DR7.GD = 0) : t.DR7.GD = 0 := by
  have hdr : t.DR7 = s.DR7 := congrArg CtlUView.dr7 h
  rw [hdr]; exact hgd

theorem cpl_of_ctlUView {σ : Type} {s t : X86.State σ} (h : ctlUView t = ctlUView s)
    (hu : UserMode s) : UserMode t :=
  ⟨(congrArg CtlUView.cpl h).trans hu.1, (congrArg CtlUView.cr0 h).trans hu.2.1,
    (congrArg (fun v => v.efer.LMA) h).trans hu.2.2⟩

/-- The state in user mode: CPL 3, Linux's CR0, long mode active. A state in user mode itself. -/
def withCPL3 {σ : Type} (st : X86.State σ) : X86.State σ :=
  { st with CPL := 3, CR0 := 0x80050033, IA32_EFER := { st.IA32_EFER with LMA := 1 } }

theorem withCPL3_eq {σ : Type} {s : X86.State σ} (h : UserMode s) : withCPL3 s = s := by
  obtain ⟨hcpl, hcr0, hlma⟩ := h
  have he : ({ s.IA32_EFER with LMA := 1 } : EFER_Inputs) = s.IA32_EFER := by
    rw [← hlma]
  unfold withCPL3
  rw [he, ← hcpl, ← hcr0]

/-! ### Monad combinator lemmas -/

theorem keeps_pure {ε σ α : Type} (a : α) : Keeps (pure a : SpecM ε (X86.State σ) α) :=
  fun _ _ _ _ => rfl

theorem keeps_get {ε σ : Type} : Keeps (get : SpecM ε (X86.State σ) (X86.State σ)) :=
  fun _ _ _ _ => rfl

theorem keeps_throw {ε σ α : Type} (e : Error ε) : Keeps (throw e : SpecM ε (X86.State σ) α) :=
  fun _ _ _ _ => rfl

theorem keeps_modify {ε σ : Type} (f : X86.State σ → X86.State σ)
    (hf : ∀ s, s.DR7.GD = 0 → ctlUView (f s) = ctlUView s) :
    Keeps (modify f : SpecM ε (X86.State σ) Unit) :=
  fun s hgd _ _ => hf s hgd

theorem keeps_modifyGet {ε σ α : Type} (f : X86.State σ → α × X86.State σ)
    (hf : ∀ s, s.DR7.GD = 0 → ctlUView (f s).2 = ctlUView s) :
    Keeps (modifyGet f : SpecM ε (X86.State σ) α) :=
  fun s hgd _ _ => hf s hgd

theorem keeps_bind {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (k : α → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hk : ∀ a, Keeps (k a)) : Keeps (x >>= k) := by
  intro s hgd hcpl hne
  have hx' : NotEnded (x s).1 → ctlUView (x s).2 = ctlUView s := hx s hgd hcpl
  change NotEnded ((x >>= k) s).1 at hne
  change ctlUView ((x >>= k) s).2 = ctlUView s
  rw [LinuxUserProofs.Generated.run_bind] at hne ⊢
  revert hne
  cases h : x s with
  | mk r s' =>
    rw [h] at hx'
    intro hne
    cases r with
    | error e => exact hx' (fun b eq => hne b (by cases eq; rfl))
    | ok a =>
      have h1 : ctlUView s' = ctlUView s := hx' (notEnded_ok a)
      exact (hk a s' (dr7_gd_of_ctlUView h1 hgd) (cpl_of_ctlUView h1 hcpl) hne).trans h1

/-- Reading the state at CPL 3: the continuation may assume the read state has CPL 3. -/
theorem keeps_get_bind_cpl {ε σ β : Type} (k : X86.State σ → SpecM ε (X86.State σ) β)
    (hk : ∀ st, Keeps (k (withCPL3 st))) : Keeps (get >>= k) := by
  intro s hgd hcpl hne
  have h := hk s s hgd hcpl
  rw [withCPL3_eq hcpl] at h
  exact h hne

/-- A first computation that fails from every CPL-3 state: the continuation never runs. -/
theorem keeps_bind_dead {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (k : α → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (E : X86.State σ → Error ε)
    (dead : ∀ st, (x.run (withCPL3 st)).1 = .error (E st)) : Keeps (x >>= k) := by
  intro s hgd hcpl hne
  have he := dead s
  rw [withCPL3_eq hcpl] at he
  have hx' : NotEnded (x s).1 → ctlUView (x s).2 = ctlUView s := hx s hgd hcpl
  change NotEnded ((x >>= k) s).1 at hne
  change ctlUView ((x >>= k) s).2 = ctlUView s
  rw [LinuxUserProofs.Generated.run_bind] at hne ⊢
  revert hne
  cases h : x s with
  | mk r s' =>
    rw [h] at hx'
    have he' : (x s).1 = .error (E s) := he
    rw [h] at he'
    have hr : r = .error (E s) := he'
    subst hr
    intro hne
    exact hx' (fun b eq => hne b (by injection eq with h; rw [h]))

/-- A computation that fails, leaving the state, from every user-mode state. -/
theorem keeps_of_dead {ε σ α : Type} (x : SpecM ε (X86.State σ) α) (E : X86.State σ → Error ε)
    (dead : ∀ st, x.run (withCPL3 st) = (.error (E st), withCPL3 st)) : Keeps x := by
  intro s _ hu _
  have h := dead s
  rw [withCPL3_eq hu] at h
  rw [h]

theorem keeps_seqRight {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (y : Unit → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hy : Keeps (y ())) : Keeps (SeqRight.seqRight x y) :=
  keeps_bind x (fun _ => y ()) hx (fun _ => hy)

theorem keeps_seqLeft {ε σ α β : Type} (x : SpecM ε (X86.State σ) α) (y : Unit → SpecM ε (X86.State σ) β)
    (hx : Keeps x) (hy : Keeps (y ())) : Keeps (SeqLeft.seqLeft x y) :=
  keeps_bind x (fun a => y () >>= fun _ => pure a) hx
    (fun a => keeps_bind (y ()) (fun _ => pure a) hy (fun _ => keeps_pure a))

theorem keeps_map {ε σ α β : Type} (f : α → β) (x : SpecM ε (X86.State σ) α)
    (hx : Keeps x) : Keeps (f <$> x) := by
  intro s hgd hcpl hne
  have hx' : NotEnded (x s).1 → ctlUView (x s).2 = ctlUView s := hx s hgd hcpl
  change NotEnded (ExceptT.map f x s).1 at hne
  change ctlUView (ExceptT.map f x s).2 = ctlUView s
  simp only [ExceptT.map, ExceptT.mk, bind, StateT.bind, pure] at hne ⊢
  revert hne
  cases h : x s with
  | mk r s' =>
    rw [h] at hx'
    intro hne
    cases r with
    | error e => exact hx' (fun b eq => hne b (by cases eq; rfl))
    | ok a => exact hx' (notEnded_ok a)

/-- The handler passes an ended execution on. -/
def PassesEnd {ε σ α : Type} (h : Error ε → SpecM ε (X86.State σ) α) : Prop :=
  ∀ b s, (h (.executionEnded b)).run s = (.error (.executionEnded b), s)

theorem keeps_tryCatch {ε σ α : Type} (x : SpecM ε (X86.State σ) α)
    (h : Error ε → SpecM ε (X86.State σ) α) (hx : Keeps x) (hh : ∀ e, Keeps (h e))
    (hend : PassesEnd h) : Keeps (tryCatch x h) := by
  intro s hgd hcpl hne
  have hx' : NotEnded (x s).1 → ctlUView (x s).2 = ctlUView s := hx s hgd hcpl
  change NotEnded ((tryCatch x h) s).1 at hne
  change ctlUView ((tryCatch x h) s).2 = ctlUView s
  rw [LinuxUserProofs.Generated.run_try] at hne ⊢
  revert hne
  cases hxr : x s with
  | mk r s' =>
    rw [hxr] at hx'
    intro hne
    cases r with
    | ok a => exact hx' (notEnded_ok a)
    | error e =>
      have notEnd : NotEnded (.error e : Except (Error ε) α) := by
        intro b eq
        cases eq
        exact hne b (congrArg Prod.fst (hend b s'))
      have h1 : ctlUView s' = ctlUView s := hx' notEnd
      exact (hh e s' (dr7_gd_of_ctlUView h1 hgd) (cpl_of_ctlUView h1 hcpl) hne).trans h1

/-- The adapter maps an ended execution to an ended execution. -/
def AdaptsEnd {ε ε' : Type} (f : Error ε → Error ε') : Prop :=
  ∀ b, f (.executionEnded b) = .executionEnded b

theorem keeps_adapt {ε ε' σ α : Type} (f : Error ε → Error ε') (x : SpecM ε (X86.State σ) α)
    (hx : Keeps x) (hf : AdaptsEnd f) : Keeps (ExceptT.adapt f x) := by
  intro s hgd hcpl hne
  have hx' : NotEnded (x s).1 → ctlUView (x s).2 = ctlUView s := hx s hgd hcpl
  change NotEnded ((ExceptT.adapt f x) s).1 at hne
  change ctlUView ((ExceptT.adapt f x) s).2 = ctlUView s
  rw [LinuxUserProofs.Generated.run_adapt] at hne ⊢
  refine hx' ?_
  intro b eq
  apply hne b
  simp only [eq, Except.mapError, hf b]

theorem keeps_liftExcept {ε σ α : Type} (x : Except (Error ε) α) :
    Keeps (MonadLift.monadLift x : SpecM ε (X86.State σ) α) :=
  fun _ _ _ _ => rfl

theorem keeps_liftExceptEmpty {ε σ α : Type} (x : Except (Error Empty) α) :
    Keeps (liftM x : SpecM ε (X86.State σ) α) :=
  fun _ _ _ _ => rfl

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

theorem pkeeps_pure {ε σ α : Type} (a : α) : PKeeps (pure a : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ _ _ h _ => by cases h; rfl

theorem pkeeps_get {ε σ : Type} : PKeeps (get : PartialSpecM ε (X86.State σ) (X86.State σ)) :=
  fun _ _ _ _ _ h _ => by cases h; rfl

theorem pkeeps_throw {ε σ α : Type} (e : Error ε) : PKeeps (throw e : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ _ _ h _ => by cases h; rfl

theorem pkeeps_modify {ε σ : Type} (f : X86.State σ → X86.State σ)
    (hf : ∀ s, s.DR7.GD = 0 → ctlUView (f s) = ctlUView s) :
    PKeeps (modify f : PartialSpecM ε (X86.State σ) Unit) :=
  fun s r t hgd _ h _ => by cases h; exact hf s hgd

theorem pkeeps_modifyGet {ε σ α : Type} (f : X86.State σ → α × X86.State σ)
    (hf : ∀ s, s.DR7.GD = 0 → ctlUView (f s).2 = ctlUView s) :
    PKeeps (modifyGet f : PartialSpecM ε (X86.State σ) α) :=
  fun s r t hgd _ h _ => by cases h; exact hf s hgd

theorem pkeeps_liftTotal {ε σ α : Type} (x : SpecM ε (X86.State σ) α) (hx : Keeps x) :
    PKeeps (liftTotal x) := by
  intro s r t hgd hcpl h hne
  change some (x.run s) = some (r, t) at h
  have h1 := hx s hgd hcpl
  cases hxr : x.run s with
  | mk rx sx =>
    rw [hxr] at h h1
    cases h
    exact h1 hne

theorem pkeeps_liftExcept {ε σ α : Type} (x : Except (Error ε) α) :
    PKeeps (MonadLift.monadLift x : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ _ _ h _ => by cases h; rfl

theorem pkeeps_liftExceptEmpty {ε σ α : Type} (x : Except (Error Empty) α) :
    PKeeps (liftM x : PartialSpecM ε (X86.State σ) α) :=
  fun _ _ _ _ _ h _ => by cases h; rfl

theorem pkeeps_liftPartialResult {ε σ α : Type} (x : PartialResult ε α) :
    PKeeps (MonadLift.monadLift x : PartialSpecM ε (X86.State σ) α) := by
  intro s r t _ _ h _
  change Option.map (fun result => (result, s)) x.run = some (r, t) at h
  cases hx : x.run with
  | none => simp [hx] at h
  | some v => simp [hx] at h; cases h.2; rfl

theorem pkeeps_liftPartialResultEmpty {ε σ α : Type} (x : PartialResult Empty α) :
    PKeeps ((fun state => Option.map (fun result => (result, state))
      (ExceptT.adapt (Error.widen (exception := ε)) x).run) : PartialSpecM ε (X86.State σ) α) := by
  intro s r t _ _ h _
  change Option.map (fun result => (result, s)) (ExceptT.adapt (Error.widen (exception := ε)) x).run = some (r, t) at h
  cases ho : (ExceptT.adapt (Error.widen (exception := ε)) x).run with
  | none => rw [ho] at h; cases h
  | some v => rw [ho] at h; cases h; rfl

theorem pkeeps_bind {ε σ α β : Type} (x : PartialSpecM ε (X86.State σ) α)
    (k : α → PartialSpecM ε (X86.State σ) β) (hx : PKeeps x) (hk : ∀ a, PKeeps (k a)) :
    PKeeps (x >>= k) := by
  intro s r t hgd hcpl h hne
  change ((x >>= k) s) = some (r, t) at h
  rw [LinuxUserProofs.Generated.prun_bind] at h
  cases hxr : x s with
  | none => simp [hxr] at h
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [hxr, Option.bind_some] at h
    cases rx with
    | error e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, ht⟩ := h
      subst hr; subst ht
      exact hx s _ _ hgd hcpl hxr (fun b eq => hne b (by cases eq; rfl))
    | ok a =>
      have h1 := hx s _ s' hgd hcpl hxr (notEnded_ok a)
      exact (hk a s' r t (dr7_gd_of_ctlUView h1 hgd) (cpl_of_ctlUView h1 hcpl) h hne).trans h1

theorem pkeeps_get_bind_cpl {ε σ β : Type} (k : X86.State σ → PartialSpecM ε (X86.State σ) β)
    (hk : ∀ st, PKeeps (k (withCPL3 st))) : PKeeps (get >>= k) := by
  intro s r t hgd hcpl h hne
  have h' := hk s s r t hgd hcpl
  rw [withCPL3_eq hcpl] at h'
  exact h' h hne

theorem pkeeps_bind_dead {ε σ α β : Type} (x : PartialSpecM ε (X86.State σ) α)
    (k : α → PartialSpecM ε (X86.State σ) β) (hx : PKeeps x) (E : X86.State σ → Error ε)
    (T : X86.State σ → X86.State σ)
    (dead : ∀ st, x.run (withCPL3 st) = some (.error (E st), T st)) : PKeeps (x >>= k) := by
  intro s r t hgd hcpl h hne
  have he := dead s
  rw [withCPL3_eq hcpl] at he
  change ((x >>= k) s) = some (r, t) at h
  rw [LinuxUserProofs.Generated.prun_bind] at h
  have he' : x s = some (.error (E s), T s) := he
  rw [he'] at h
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, ht⟩ := h
  subst hr; subst ht
  exact hx s _ _ hgd hcpl he' (fun b eq => hne b (by injection eq with h; rw [h]))

theorem pkeeps_of_dead {ε σ α : Type} (x : PartialSpecM ε (X86.State σ) α) (E : X86.State σ → Error ε)
    (dead : ∀ st, x.run (withCPL3 st) = some (.error (E st), withCPL3 st)) : PKeeps x := by
  intro s r t _ hu h _
  have h' := dead s
  rw [withCPL3_eq hu] at h'
  rw [h'] at h
  cases h
  rfl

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
  intro s r t hgd hcpl hr hne
  change ExceptT.map f x s = some (r, t) at hr
  simp only [ExceptT.map, ExceptT.mk, bind, StateT.bind, pure] at hr
  cases h : x s with
  | none => simp [h] at hr
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [h, Option.bind_some] at hr
    cases rx with
    | error e =>
      simp only [StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨hr1, hr2⟩ := hr
      subst hr1; subst hr2
      exact hx s _ _ hgd hcpl h (fun b eq => hne b (by cases eq; rfl))
    | ok a =>
      simp only [StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2 ▸ hx s _ s' hgd hcpl h (notEnded_ok a)

/-- The handler passes an ended execution on (partial form). -/
def PPassesEnd {ε σ α : Type} (h : Error ε → PartialSpecM ε (X86.State σ) α) : Prop :=
  ∀ b s, (h (.executionEnded b)).run s = some (.error (.executionEnded b), s)

theorem pkeeps_tryCatch {ε σ α : Type} (x : PartialSpecM ε (X86.State σ) α)
    (h : Error ε → PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) (hh : ∀ e, PKeeps (h e))
    (hend : PPassesEnd h) : PKeeps (tryCatch x h) := by
  intro s r t hgd hcpl hr hne
  change (tryCatch x h) s = some (r, t) at hr
  rw [LinuxUserProofs.Generated.prun_try] at hr
  cases hxr : x s with
  | none => simp [hxr] at hr
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp only [hxr, Option.bind_some] at hr
    cases rx with
    | ok a =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2 ▸ hx s _ s' hgd hcpl hxr (notEnded_ok a)
    | error e =>
      have notEnd : NotEnded (.error e : Except (Error ε) α) := by
        intro b eq
        cases eq
        have e2 : some (r, t) = some (.error (.executionEnded b), s') := hr.symm.trans (hend b s')
        simp only [Option.some.injEq, Prod.mk.injEq] at e2
        exact hne b e2.1
      have h1 := hx s _ s' hgd hcpl hxr notEnd
      exact (hh e s' r t (dr7_gd_of_ctlUView h1 hgd) (cpl_of_ctlUView h1 hcpl) hr hne).trans h1

theorem pkeeps_adapt {ε ε' σ α : Type} (f : Error ε → Error ε')
    (x : PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) (hf : AdaptsEnd f) :
    PKeeps (ExceptT.adapt f x) := by
  intro s r t hgd hcpl hr hne
  change (ExceptT.adapt f x) s = some (r, t) at hr
  rw [LinuxUserProofs.Generated.prun_adapt] at hr
  cases hxr : x s with
  | none => simp [hxr] at hr
  | some p =>
    rcases p with ⟨rx, s'⟩
    simp [hxr] at hr
    obtain ⟨hr1, hr2⟩ := hr
    subst hr2
    refine hx s rx _ hgd hcpl hxr ?_
    intro b eq
    subst eq
    subst hr1
    exact hne b (by simp [Except.mapError, hf b])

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

section Loops
open Lean.Order

private theorem flat_cases {T : Type} {x y : Option T} (h : x ⊑ y) : x = none ∨ x = y := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

private theorem admissible_pkeeps {ε σ α β : Type} :
    admissible (fun (f : β → PartialSpecM ε (X86.State σ) α) => ∀ b, PKeeps (f b)) := by
  intro c hc hall b s r t hgd hcpl hrun hne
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
  exact hall g hg b s r t hgd hcpl hgb hne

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

/-! ### Bit-level RFLAGS and DR7 preservation lemmas -/

private theorem extractLsb'_setSlice_disjoint (x : Bits 64) (start width : Nat) (val : Bits width)
    (pos : Nat) (hpos : pos < 64) (hdisj : pos + 1 ≤ start ∨ start + width ≤ pos) :
    BitVec.extractLsb' pos 1 (setSlice x start width val) = BitVec.extractLsb' pos 1 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_extractLsb', Nat.add_zero, show (0 : Nat) < 1 by omega, decide_true,
    Bool.true_and]
  rw [X86Proofs.getLsbD_setSlice x start width val pos hpos]
  simp [show ¬(start ≤ pos ∧ pos < start + width) by omega]

theorem ctlUView_orRFLAGS_rf {σ : Type} (s : X86.State σ) :
    ctlUView { s with RFLAGS := s.RFLAGS ||| 0x0000000000010000 } = ctlUView s := rfl

/-! ### Base lemmas for platform bindings and runtime primitives -/

theorem keeps_UNSPECIFIED {ε σ : Type} {size : Int} :
    Keeps (@X86.UNSPECIFIED σ ε size) := by
  intro s _ _ _
  show ctlUView (ExceptT.run (@X86.UNSPECIFIED σ ε size) s).2 = ctlUView s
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

theorem keeps_calculate_pf_err {σ : Type} (lin : Address_Translation) (mode : Memory_Access_Type) (np : Bool) :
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

theorem keeps_platform_pageFault {α : Type} (lin : Address_Translation) (mode : Memory_Access_Type) (np : Bool) :
    Keeps (Platform.pageFault (α := α) lin mode np) := by
  unfold Platform.pageFault
  exact keeps_bind _ _ (keeps_calculate_pf_err lin mode np) fun _ => keeps_liftExcept _

theorem keeps_platform_fragment (lin : Address_Translation) (mode : Memory_Access_Type) (pf : Bool) :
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
  · simp only [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
    split
    · rfl
    · simp only [LinuxUserProofs.Generated.run_bind, run_get_state, run_pure_state]
      split <;> rfl

private theorem flagsToSave_run {σ : Type} (ev : Vectored_Event_Type) (vec : Int) (s : X86.State σ) :
    ((Flags_To_Save_On_Exception ev vec) s).2 = s ∧
    ∀ fl, ((Flags_To_Save_On_Exception ev vec) s).1 = .ok fl →
      fl = s.RFLAGS ∨ fl = (s.RFLAGS ||| 0x0000000000010000) := by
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

private theorem shouldPushErr_run {σ : Type} (ev : Vectored_Event_Type) (vec : Int) (s : X86.State σ) :
    ((Should_Push_Error_Code ev vec) s).2 = s := by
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
        intro s _ _ _
        change ctlUView ((do
          let flags ← Flags_To_Save_On_Exception ev vec
          let hasCode ← Should_Push_Error_Code ev vec
          let trap : Trap := {
            vector := vec.toNat, errorCode := if hasCode then some (err.setWidth 64) else none
            cr2 := if vec == PF_Exception then cpu.CR2 else task.signalFault.cr2 }
          modify fun state => { state with
            RIP := ip, RFLAGS := flags, Branch_Taken := true
            external := state.external.setTask tid { task with phase := .trapped trap } } : SpecM _ _ Unit) s).2 = ctlUView s
        rw [LinuxUserProofs.Generated.run_bind]
        have ⟨hfst, hfl⟩ := flagsToSave_run ev vec s
        cases hf : (Flags_To_Save_On_Exception ev vec) s with
        | mk r1 s1 =>
          rw [hf] at hfst hfl
          dsimp only at hfst hfl
          subst s1
          cases r1 with
          | error e => rfl
          | ok fl =>
            dsimp only
            rw [LinuxUserProofs.Generated.run_bind]
            have hsp := shouldPushErr_run ev vec s
            cases hs : (Should_Push_Error_Code ev vec) s with
            | mk r2 s2 =>
              rw [hs] at hsp
              dsimp only at hsp
              subst s2
              cases r2 with
              | error e => rfl
              | ok hc =>
                dsimp only
                rcases hfl fl rfl with rfl | rfl
                · rfl
                · exact ctlUView_orRFLAGS_rf s
      | _ => exact keeps_throw _

theorem keeps_forIn_range {ε σ β : Type} (rg : Std.Legacy.Range) (init : β)
    (f : Nat → β → SpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, Keeps (f a b)) : Keeps (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact keeps_forIn_list _ init f hf

theorem pkeeps_forIn_range {ε σ β : Type} (rg : Std.Legacy.Range) (init : β)
    (f : Nat → β → PartialSpecM ε (X86.State σ) (ForInStep β))
    (hf : ∀ a b, PKeeps (f a b)) : PKeeps (forIn rg init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pkeeps_forIn_list _ init f hf

theorem keeps_ndrec {ε σ α : Type} {γ : Sort _} {u v : γ} (h : u = v)
    (x : SpecM ε (X86.State σ) α) (hx : Keeps x) :
    Keeps (@Eq.ndrec γ u (fun _ => SpecM ε (X86.State σ) α) x v h) := by
  cases h; exact hx

theorem pkeeps_ndrec {ε σ α : Type} {γ : Sort _} {u v : γ} (h : u = v)
    (x : PartialSpecM ε (X86.State σ) α) (hx : PKeeps x) :
    PKeeps (@Eq.ndrec γ u (fun _ => PartialSpecM ε (X86.State σ) α) x v h) := by
  cases h; exact hx

theorem keeps_of_snd_eq {ε σ α : Type} (x : SpecM ε (X86.State σ) α)
    (h : ∀ s, (x s).2 = s) : Keeps x :=
  fun s _ _ _ => congrArg ctlUView (h s)

theorem keeps_ite_pos {ε σ α : Type} (c : Prop) [Decidable c] (hc : c)
    (t e : SpecM ε (X86.State σ) α) (ht : Keeps t) : Keeps (if c then t else e) := by
  simpa [hc] using ht

theorem keeps_ite_neg {ε σ α : Type} (c : Prop) [Decidable c] (hc : ¬c)
    (t e : SpecM ε (X86.State σ) α) (he : Keeps e) : Keeps (if c then t else e) := by
  simpa [hc] using he

theorem pkeeps_ite_pos {ε σ α : Type} (c : Prop) [Decidable c] (hc : c)
    (t e : PartialSpecM ε (X86.State σ) α) (ht : PKeeps t) : PKeeps (if c then t else e) := by
  simpa [hc] using ht

theorem pkeeps_ite_neg {ε σ α : Type} (c : Prop) [Decidable c] (hc : ¬c)
    (t e : PartialSpecM ε (X86.State σ) α) (he : PKeeps e) : PKeeps (if c then t else e) := by
  simpa [hc] using he

theorem extractLsb'_setSlice_bool (x : Bits 64) (start width : Nat) (val : Bits width) (pos : Nat)
    (h : (decide (pos < 64) && (decide (pos + 1 ≤ start) || decide (start + width ≤ pos))) = true) :
    BitVec.extractLsb' pos 1 (setSlice x start width val) = BitVec.extractLsb' pos 1 x := by
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact extractLsb'_setSlice_disjoint x start width val pos (of_decide_eq_true h1)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq] at h2; exact h2)

theorem setDR7_gd0_eq {σ : Type} (s : X86.State σ) (hgd : s.DR7.GD = 0) :
    setSlice s.DR7 13 1 (0b0 : Runtime.Bit) = s.DR7 := by
  have hbit : s.DR7.getLsbD 13 = false := by
    have h := congrArg (fun b : BitVec 1 => b.getLsbD 0) hgd
    simpa [DR7_Inputs.GD] using h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [X86Proofs.getLsbD_setSlice s.DR7 13 1 (0b0 : Runtime.Bit) i hi]
  by_cases h13 : i = 13
  · subst h13
    simpa using hbit.symm
  · simp [show ¬(13 ≤ i ∧ i < 13 + 1) by omega]

theorem ctlUView_eq_of_fields {σ : Type} {s t : X86.State σ}
    (hefer : t.IA32_EFER = s.IA32_EFER) (hcr0 : t.CR0 = s.CR0) (hcr4 : t.CR4 = s.CR4)
    (hdr7 : t.DR7 = s.DR7) (hvmx : t.VMX_Operation_Mode = s.VMX_Operation_Mode)
    (hsmm : t.«SMM::In_SMM» = s.«SMM::In_SMM») (hev : t.Current_Event = s.Current_Event)
    (haet : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL) (hthread : t.Thread_Status = s.Thread_Status)
    (hmsr : t.«MSRLIST::In_Process» = s.«MSRLIST::In_Process») (hxcr0 : t.XCR0 = s.XCR0)
    (hpat : t.IA32_PAT = s.IA32_PAT) (hmdt : t.IA32_MTRR_DEF_TYPE = s.IA32_MTRR_DEF_TYPE)
    (hmfx : t.MTRR_Fixed = s.MTRR_Fixed) (hmb : t.MTRR_Base = s.MTRR_Base)
    (hmm : t.MTRR_Mask = s.MTRR_Mask) (hsb : t.IA32_SMRR_PHYSBASE = s.IA32_SMRR_PHYSBASE)
    (hsm : t.IA32_SMRR_PHYSMASK = s.IA32_SMRR_PHYSMASK) (hlstar : t.IA32_LSTAR = s.IA32_LSTAR)
    (hcpl : t.CPL = s.CPL) :
    ctlUView t = ctlUView s := by
  simp only [ctlUView, hefer, hcr0, hcr4, hdr7, hvmx, hsmm, hev, haet, hthread, hmsr, hxcr0, hpat, hmdt,
    hmfx, hmb, hmm, hsb, hsm, hlstar, hcpl]

end ProvableZdr.Gate.Proof.Census.KeepsCtlU
