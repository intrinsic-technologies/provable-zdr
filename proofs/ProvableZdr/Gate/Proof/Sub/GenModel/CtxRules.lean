import LinuxUserProofs.Generated.FrameRules
import X86Proofs.Step.ReadyToStepCore
import X86Proofs.Core.Runtime

/-!
# Context frames of generated computations (`Ctx`)

For `TrapContextReady`. This is the frame of `FrameRules.lean`: the controls stay at the constants
of a `Frame.Param`, and the processor is in user mode as the flags say. Here user mode (`User`) also
needs a clean thread context (`Clean`): a flat 64-bit code segment, TF clear, no interrupt
shadow and no debug-trap latch (RF aside: fault delivery sets it). On top of that, a raised page
fault leaves the processor in user mode (`Raised`); other raises may happen anywhere (`STI` writes
its interrupt shadow before its #GP check). A failure keeps user mode where the computation keeps
it on success (`errF`).

The rules have the names and hypotheses of `FrameRules.lean`, with these changes:
* `err_rel` and `const_rel2` need user mode; `err_rel_nr`/`err_rel_npf` and `const_rel2_nr` raise
  nothing (no page fault) and do not;
* `adapt_rel` needs the error map to make page faults only from page faults (`Error.widen` does);
* `tryCatch_rel` takes the handler on a raised exception record, which starts in user mode on a
  page fault and wherever the body keeps user mode, and fails otherwise (`FRel`, on a raise of
  another vector); `tryCatch_rel_u` is the case of a body that needs and keeps user mode. Both need
  the handler to rethrow every other error (`Rethrows`). Their flags lose user mode only where
  the body or handler may (`tryFlags`);
* `modify_rel` takes `Keeps` (the update keeps user mode) in place of `CPLMode`, built part by part
  with `User.of_parts`;
* `get_bind_u` reads in user mode, for a later update that restores what it read.
-/

namespace LinuxUserProofs.Generated.Ctx

open X86 X86.Runtime LinuxUserProofs.Generated
open LinuxUserProofs.Generated.Frame (Param ctl fixC fix_eq)

variable {σ ε α β : Type}

/-- The readiness fields a thread context holds, RF aside (fault delivery sets RF). A conjunction
of field facts rather than a structure, so that an update of other fields keeps it by definitional
unfolding. -/
def Clean (a : X86.State σ) : Prop :=
  X86Proofs.FlatCode64 a.CS ∧ Prelude.RFLAGS.TrapFlagClear a.RFLAGS ∧
    a.Event_Blocked.STI_BLOCKING = false ∧
    a.Event_Blocked.MOVSS_BLOCKING = false ∧ a.Debug_Single_Step_Trap_Detected = false ∧
    a.Debug_Task_Switch_Trap_Detected = false ∧ a.Debug_Breakpoint_Trap_Detected = false ∧
    a.Debug_Bus_Lock_Trap_Detected = false

section CleanParts
variable {a : X86.State σ} (h : Clean a)
include h
theorem Clean.cs : X86Proofs.FlatCode64 a.CS := h.1
theorem Clean.tf : Prelude.RFLAGS.TrapFlagClear a.RFLAGS := h.2.1
theorem Clean.sti : a.Event_Blocked.STI_BLOCKING = false := h.2.2.1
theorem Clean.movss : a.Event_Blocked.MOVSS_BLOCKING = false := h.2.2.2.1
theorem Clean.singleStep : a.Debug_Single_Step_Trap_Detected = false := h.2.2.2.2.1
theorem Clean.taskSwitch : a.Debug_Task_Switch_Trap_Detected = false := h.2.2.2.2.2.1
theorem Clean.breakpoint : a.Debug_Breakpoint_Trap_Detected = false := h.2.2.2.2.2.2.1
theorem Clean.busLock : a.Debug_Bus_Lock_Trap_Detected = false := h.2.2.2.2.2.2.2
end CleanParts

/-- User mode, no pending event, a clean thread context. -/
def User (a : X86.State σ) : Prop := a.CPL = 3 ∧ a.Current_Event = .No_Event ∧ Clean a

/-- User mode survives a change that keeps each of its parts. -/
theorem User.of_parts {a b : X86.State σ} (u : User a)
    (cpl : a.CPL = 3 → b.CPL = 3)
    (ev : a.Current_Event = .No_Event → b.Current_Event = .No_Event)
    (cs : X86Proofs.FlatCode64 a.CS → X86Proofs.FlatCode64 b.CS)
    (tf : Prelude.RFLAGS.TrapFlagClear a.RFLAGS → Prelude.RFLAGS.TrapFlagClear b.RFLAGS)
    (sti : a.Event_Blocked.STI_BLOCKING = false → b.Event_Blocked.STI_BLOCKING = false)
    (movss : a.Event_Blocked.MOVSS_BLOCKING = false → b.Event_Blocked.MOVSS_BLOCKING = false)
    (singleStep : a.Debug_Single_Step_Trap_Detected = false → b.Debug_Single_Step_Trap_Detected = false)
    (taskSwitch : a.Debug_Task_Switch_Trap_Detected = false → b.Debug_Task_Switch_Trap_Detected = false)
    (breakpoint : a.Debug_Breakpoint_Trap_Detected = false → b.Debug_Breakpoint_Trap_Detected = false)
    (busLock : a.Debug_Bus_Lock_Trap_Detected = false → b.Debug_Bus_Lock_Trap_Detected = false) :
    User b := by
  refine ⟨cpl u.1, ev u.2.1, ?_⟩
  unfold Clean
  exact ⟨cs (Clean.cs u.2.2), tf (Clean.tf u.2.2), sti (Clean.sti u.2.2),
    movss (Clean.movss u.2.2), singleStep (Clean.singleStep u.2.2),
    taskSwitch (Clean.taskSwitch u.2.2), breakpoint (Clean.breakpoint u.2.2),
    busLock (Clean.busLock u.2.2)⟩

theorem User.clean {a : X86.State σ} (u : User a) : Clean a := u.2.2

/-! ## Flag bits of `setSlice` -/

/-- A slice that misses bit `k` keeps it. -/
theorem extract_setSlice_out (x : BitVec 64) (lo w : Nat) (v : BitVec w) (k : Nat) (hk : k < 64)
    (h : k < lo ∨ lo + w ≤ k) : (setSlice x lo w v).extractLsb' k 1 = x.extractLsb' k 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (by omega : i = 0) with rfl
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.add_zero]
  rw [X86Proofs.getLsbD_setSlice _ _ _ _ _ hk]
  have : ¬ (lo ≤ k ∧ k < lo + w) := by omega
  simp only [this, ite_false]

/-- A slice that misses TF keeps it clear. -/
theorem tf_setSlice {x : X86.RFLAGS_Type} {lo w : Nat} {v : BitVec w}
    (h : decide (8 < lo ∨ lo + w ≤ 8) = true) (t : Prelude.RFLAGS.TrapFlagClear x) :
    Prelude.RFLAGS.TrapFlagClear (setSlice x lo w v) := by
  refine ⟨?_⟩
  have e := extract_setSlice_out x lo w v 8 (by decide) (of_decide_eq_true h)
  change (setSlice x lo w v).extractLsb' 8 1 = 0
  rw [e]
  exact t.tf

/-- A slice that misses RF keeps it clear. -/
theorem rf_setSlice {x : X86.RFLAGS_Type} {lo w : Nat} {v : BitVec w}
    (h : decide (16 < lo ∨ lo + w ≤ 16) = true) (t : Prelude.RFLAGS.ResumeFlagClear x) :
    Prelude.RFLAGS.ResumeFlagClear (setSlice x lo w v) := by
  refine ⟨?_⟩
  have e := extract_setSlice_out x lo w v 16 (by decide) (of_decide_eq_true h)
  change (setSlice x lo w v).extractLsb' 16 1 = 0
  rw [e]
  exact t.rf

/-! ## The frame -/

/-- What a processor satisfies in the frame with flags `F`. -/
def Inv (E : Param) (F : Flags) (a : X86.State σ) : Prop :=
  ctl E a = E.c ∧ (F.user = true → User a)

theorem Inv.mono {E : Param} {F G : Flags} {a : X86.State σ} (h : Inv E F a) (le : Flags.le G F) :
    Inv E G a :=
  ⟨h.1, fun g => h.2 (le.2.2 g)⟩

/-- Whether an error is a raised source exception. -/
def isRaised : Error ε → Bool
  | .raised _ => true
  | _ => false

/-- Whether a result is a raised source exception. -/
def raisedR : Except (Error ε) α → Bool
  | .error e => isRaised e
  | .ok _ => false

/-- A raised page fault (of the processor's exception type). -/
def IsPFErr (e : Error ε) : Prop :=
  ∃ (h : X86.Exception = ε) (f : X86.Helpers.Exception_Info),
    e = .raised (cast h (X86.Exception.Exception_Info f)) ∧ f.vector = 14

/-- A result that is a raised page fault. -/
def IsPF : Except (Error ε) α → Prop
  | .error e => IsPFErr e
  | .ok _ => False

theorem IsPFErr.isRaised {e : Error ε} (h : IsPFErr e) : isRaised e = true := by
  obtain ⟨_, _, rfl, _⟩ := h; rfl

theorem IsPF.raisedR {r : Except (Error ε) α} (h : IsPF r) : raisedR r = true := by
  cases r with
  | error e => exact IsPFErr.isRaised h
  | ok _ => exact h.elim

/-- A raise of another vector is not a page fault. -/
theorem not_isPFErr {f : X86.Helpers.Exception_Info} (hv : (f.vector == 14) = false) :
    ¬ IsPFErr (Error.raised (X86.Exception.Exception_Info f)) := by
  rintro ⟨h, g, e, hg⟩
  cases h
  injection e with e
  injection e with e
  subst e
  rw [hg] at hv
  exact absurd hv (by decide)

theorem not_isPF_error {e : Error ε} (he : ¬ IsPFErr e) : ¬ IsPF (.error e : Except (Error ε) α) :=
  he

theorem isPF_raised {f : X86.Helpers.Exception_Info} (hv : (f.vector == 14) = true) :
    IsPF (.error (.raised (X86.Exception.Exception_Info f)) : Except (Error X86.Exception) α) :=
  ⟨rfl, f, rfl, by simpa using hv⟩

/-- A raised page fault leaves the processor in user mode with a clean context; other raises may
happen anywhere (`STI` writes its interrupt shadow before its #GP check). -/
def Raised (r : Except (Error ε) α) (a : X86.State σ) : Prop :=
  IsPF r → User a

/-- No error of a computation without source exceptions is raised. -/
theorem raisedR_empty (r : Except (Error Empty) α) : raisedR r = false := by
  cases r with
  | ok _ => rfl
  | error e =>
    cases e with
    | raised v => exact nomatch v
    | _ => rfl

/-- A widened result is not raised. -/
theorem raisedR_widen (r : Except (Error Empty) α) :
    raisedR (r.mapError Error.widen : Except (Error ε) α) = false := by
  cases r with
  | ok _ => rfl
  | error e =>
    cases e with
    | raised v => exact nomatch v
    | _ => rfl

theorem raised_ok (v : α) (a : X86.State σ) : Raised (.ok v : Except (Error ε) α) a :=
  fun h => Bool.noConfusion h.raisedR

theorem raised_nr {e : Error ε} (he : isRaised e = false) (a : X86.State σ) :
    Raised (.error e : Except (Error ε) α) a :=
  fun h => Bool.noConfusion (he.symm.trans h.raisedR)

theorem raised_npf {e : Error ε} (he : ¬ IsPFErr e) (a : X86.State σ) :
    Raised (.error e : Except (Error ε) α) a :=
  fun h => absurd h (not_isPF_error he)

theorem raised_user {r : Except (Error ε) α} {a : X86.State σ} (h : User a) : Raised r a :=
  fun _ => h

/-- The flags after a failure: user mode stays where the computation keeps it on success
(`t.user = false`). Every rule's failures happen at states its successes could pass through. -/
def errF (F t : Flags) : Flags := ⟨F.nip, F.cr2, F.user && !t.user⟩

theorem errF_le (F t : Flags) : Flags.le (errF F t) F := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, errF]; revert a b c d e f; decide

theorem okE_none {ε' α' : Type} (r : Except ε' α') (F : Flags) :
    Flags.le (okF r (F.union Flags.none) (errF F Flags.none)) F := by
  cases r
  · exact errF_le F _
  · rw [Flags.union_none]; exact Flags.le_refl F

theorem errF_seq_left (F s t : Flags) : Flags.le (errF F (s.seq t)) (errF F s) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, errF, Flags.seq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> decide

theorem errF_seq_right (F s t : Flags) : Flags.le (errF F (s.seq t)) (errF (F.union s) t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, errF, Flags.seq, Flags.union]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> decide

theorem errF_weaker (F : Flags) {t t' : Flags} (ht : Flags.weakerb t' t = true) :
    Flags.le (errF F t') (errF F t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t; obtain ⟨g, h, i⟩ := t'
  simp only [Flags.le, errF, Flags.weakerb] at *; revert a b c d e f g h i ht; decide

theorem errF_loop (F t : Flags) : Flags.le (errF F t.loop) (errF F t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, errF, Flags.loop]; revert a b c d e f; decide

theorem errF_loop_step (F t : Flags) : Flags.le (errF F t.loop) (errF (F.union t) t.loop) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := t
  simp only [Flags.le, errF, Flags.loop, Flags.union]; revert a b c d e f; decide

theorem errF_user {F t : Flags} (hF : F.user = true) (ht : t.user = false) :
    (errF F t).user = true := by
  simp only [errF, hF, ht, Bool.not_false, Bool.and_self]

/-- A total computation keeps the controls and user mode as the flags say, also when it fails,
and raises a page fault only in user mode. -/
def SRel (E : Param) (r t : Flags) (x : M ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a →
    Inv E (okF (x a).1 (F.union t) (errF F t)) (x a).2 ∧ Raised (x a).1 (x a).2

def POut (E : Param) (G F : Flags) : Option (Except (Error ε) α × X86.State σ) → Prop
  | none => True
  | some p => Inv E (okF p.1 G F) p.2 ∧ Raised p.1 p.2

theorem POut.mono {E : Param} {G F G' F' : Flags} {u : Option (Except (Error ε) α × X86.State σ)}
    (h : POut E G F u) (hg : Flags.le G' G) (hf : Flags.le F' F) : POut E G' F' u := by
  cases u with
  | none => trivial
  | some p => exact ⟨Inv.mono h.1 (okF_le _ hg hf), h.2⟩

/-- A computation that may diverge keeps the frame when it returns. -/
def PRel (E : Param) (r t : Flags) (x : PM ε σ α) : Prop :=
  ∀ (F : Flags) (a : X86.State σ), Flags.le r F → Inv E F a → POut E (F.union t) (errF F t) (x a)

variable {E : Param}

/-- The flags of a `try`: user mode is lost only where the body or the handler may lose it. -/
def tryFlags (s t : Flags) : Flags := ⟨s.nip && t.nip, s.cr2 && t.cr2, s.user || t.user⟩

theorem tryFlags_left (s t : Flags) : Flags.weakerb (tryFlags s t) s = true := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨d, e, f⟩ := t; revert a b c d e f; decide

/-- The flags a handler starts from: the body's error flags, in user mode. -/
def raiseF (F : Flags) : Flags := ⟨F.nip, F.cr2, true⟩

theorem tryFlags_right (F s t : Flags) : Flags.le (F.union (tryFlags s t)) ((raiseF F).union t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, Flags.union, raiseF, tryFlags]
  refine ⟨?_, ?_, ?_⟩
  · revert a d g; decide
  · revert b e h; decide
  · revert c f i; decide

theorem raiseF_le {r F : Flags} (le : Flags.le r F) : Flags.le (raiseF r) (raiseF F) :=
  ⟨le.1, le.2.1, fun _ => rfl⟩

theorem errF_try_left (F s t : Flags) : Flags.le (errF F (tryFlags s t)) (errF F s) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, errF, tryFlags]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> decide

theorem errF_try_right (F s t : Flags) : Flags.le (errF F (tryFlags s t)) (errF (raiseF F) t) := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h, i⟩ := t
  simp only [Flags.le, errF, tryFlags, raiseF]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> decide

theorem errF_try_user (F s t : Flags) (h : (errF F (tryFlags s t)).user = true) :
    (errF F s).user = true := by
  obtain ⟨a, b, c⟩ := F; obtain ⟨d, e, f⟩ := s; obtain ⟨g, h', i⟩ := t
  simp only [errF, tryFlags] at *; revert c f i h; decide

theorem SRel.weaken {r r' t t' : Flags} {x : M ε σ α} (h : SRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : SRel E r' t' x := by
  intro F a le inv
  obtain ⟨i, rs⟩ := h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv
  exact ⟨i.mono (okF_le _ (Flags.union_mono (Flags.le_refl F) ht) (errF_weaker F ht)), rs⟩

theorem PRel.weaken {r r' t t' : Flags} {x : PM ε σ α} (h : PRel E r t x)
    (hr : Flags.leb r r' = true) (ht : Flags.weakerb t' t = true) : PRel E r' t' x := by
  intro F a le inv
  exact (h F a (Flags.le_trans (Flags.le_of_leb hr) le) inv).mono
    (Flags.union_mono (Flags.le_refl F) ht) (errF_weaker F ht)

/-! ## Leaves -/

/-- A computation that reads and writes nothing. It may raise, so it needs user mode. -/
theorem const_rel2 {x : M ε σ α} (h : ∀ a b, x a = ((x b).1, a)) :
    SRel E ⟨false, false, true⟩ Flags.none x := by
  intro F a le inv
  rw [h a a]
  exact ⟨inv.mono (okE_none _ F), raised_user (inv.2 (le.2.2 rfl))⟩

/-- A computation that reads and writes nothing and raises nothing. -/
theorem const_rel2_nr {x : M ε σ α} (h : ∀ a b, x a = ((x b).1, a))
    (hn : ∀ a, raisedR (x a).1 = false) : SRel E Flags.none Flags.none x := by
  intro F a _ inv
  have n := hn a
  rw [h a a] at n ⊢
  exact ⟨inv.mono (okE_none _ F), fun e => Bool.noConfusion (n.symm.trans e.raisedR)⟩

theorem pconst_rel2 {x : PM ε σ α} (h : ∀ a b, x a = (x b).map (fun p => (p.1, a))) :
    PRel E ⟨false, false, true⟩ Flags.none x := by
  intro F a le inv
  rw [h a a]
  rcases x a with _ | ⟨r, c⟩
  · trivial
  · exact ⟨inv.mono (okE_none _ F), raised_user (inv.2 (le.2.2 rfl))⟩

theorem pconst_rel2_nr {x : PM ε σ α} (h : ∀ a b, x a = (x b).map (fun p => (p.1, a)))
    (hn : ∀ a p, x a = some p → raisedR p.1 = false) : PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a a]
  rcases hx : x a with _ | ⟨r, c⟩
  · trivial
  · have n := hn a _ hx
    exact ⟨inv.mono (okE_none _ F), fun e => Bool.noConfusion (n.symm.trans e.raisedR)⟩

/-- A computation that returns `v` without changing the state raises nothing. -/
theorem const_ok_rel {x : M ε σ α} (v : α) (h : ∀ a, x a = (.ok v, a)) :
    SRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩

theorem pconst_ok_rel {x : PM ε σ α} (v : α) (h : ∀ a, x a = some (.ok v, a)) :
    PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩

theorem pconst_rel3 {x : PM ε σ α} (o : Option (Except (Error ε) α))
    (h : ∀ a, x a = o.map (fun r => (r, a))) : PRel E ⟨false, false, true⟩ Flags.none x := by
  intro F a le inv
  rw [h a]
  rcases o with _ | r
  · trivial
  · exact ⟨inv.mono (okE_none _ F), raised_user (inv.2 (le.2.2 rfl))⟩

theorem pconst_rel3_nr {x : PM ε σ α} (o : Option (Except (Error ε) α))
    (h : ∀ a, x a = o.map (fun r => (r, a))) (hn : ∀ r, o = some r → raisedR r = false) :
    PRel E Flags.none Flags.none x := by
  intro F a _ inv
  rw [h a]
  rcases ho : o with _ | r
  · trivial
  · have n := hn r ho
    exact ⟨inv.mono (okE_none _ F), fun e => Bool.noConfusion (n.symm.trans e.raisedR)⟩

/-- A computation that always raises: it needs user mode, and may claim anything on success. -/
theorem err_rel {x : M ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = (.error e, a)) :
    SRel E ⟨false, false, true⟩ t x := by
  intro F a le inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_user (inv.2 (le.2.2 rfl))⟩

/-- A computation that always fails without raising. -/
theorem err_rel_nr {x : M ε σ α} (t : Flags) (e : Error ε) (he : isRaised e = false)
    (h : ∀ a, x a = (.error e, a)) : SRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_nr he a⟩

theorem perr_rel {x : PM ε σ α} (t : Flags) (e : Error ε) (h : ∀ a, x a = some (.error e, a)) :
    PRel E ⟨false, false, true⟩ t x := by
  intro F a le inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_user (inv.2 (le.2.2 rfl))⟩

theorem err_rel_npf {x : M ε σ α} (t : Flags) (e : Error ε) (he : ¬ IsPFErr e)
    (h : ∀ a, x a = (.error e, a)) : SRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_npf he a⟩

theorem perr_rel_npf {x : PM ε σ α} (t : Flags) (e : Error ε) (he : ¬ IsPFErr e)
    (h : ∀ a, x a = some (.error e, a)) : PRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_npf he a⟩

theorem perr_rel_nr {x : PM ε σ α} (t : Flags) (e : Error ε) (he : isRaised e = false)
    (h : ∀ a, x a = some (.error e, a)) : PRel E Flags.none t x := by
  intro F a _ inv
  rw [h a]
  exact ⟨inv.mono (errF_le F t), raised_nr he a⟩

/-! ## Combinators -/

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
  | error e => exact ⟨post.1.mono (errF_seq_left F t1 t2), post.2⟩
  | ok v =>
    obtain ⟨post', rs⟩ := hk v (F.union t1) a' (Flags.need h2 le) post.1
    refine ⟨post'.mono (okF_le _ ?_ (errF_seq_right F t1 t2)), rs⟩
    rw [Flags.union_seq]
    exact Flags.le_refl _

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
  | error e => exact ⟨out.1.mono (errF_seq_left F t1 t2), out.2⟩
  | ok v =>
    simp only [Option.bind]
    refine (hk v (F.union t1) a' (Flags.need h2 le) out.1).mono ?_ (errF_seq_right F t1 t2)
    rw [Flags.union_seq]
    exact Flags.le_refl _

/-- The handler rethrows every error but a raised exception record, from every state. -/
def Rethrows (h : Error Exception → M Exception σ α) : Prop :=
  ∀ e, (∀ f, e ≠ .raised (.Exception_Info f)) → ∀ a, h e a = (.error e, a)

def PRethrows (h : Error Exception → PM Exception σ α) : Prop :=
  ∀ e, (∀ f, e ≠ .raised (.Exception_Info f)) → ∀ a, h e a = some (.error e, a)

/-- A handler that rethrows each kind of error but an exception record. -/
theorem rethrows_of {h : Error Exception → M Exception σ α}
    (h1 : ∀ a, h .assertionFailed a = (.error .assertionFailed, a))
    (h2 : ∀ a, h .unmatchedCase a = (.error .unmatchedCase, a))
    (h3 : ∀ b a, h (.executionEnded b) a = (.error (.executionEnded b), a))
    (h4 : ∀ a, h .uninitializedRead a = (.error .uninitializedRead, a))
    (h5 : ∀ a, h .operandTypeMismatch a = (.error .operandTypeMismatch, a))
    (h6 : ∀ m a, h (.externalFailure m) a = (.error (.externalFailure m), a))
    (h7 : ∀ v a, h (.raised (.Instruction_Ended v)) a = (.error (.raised (.Instruction_Ended v)), a))
    (h8 : ∀ v a, h (.raised (.Exception_Taken v)) a = (.error (.raised (.Exception_Taken v)), a)) :
    Rethrows h := by
  intro e ne a
  cases e with
  | assertionFailed => exact h1 a
  | unmatchedCase => exact h2 a
  | executionEnded b => exact h3 b a
  | uninitializedRead => exact h4 a
  | operandTypeMismatch => exact h5 a
  | externalFailure m => exact h6 m a
  | raised v =>
    cases v with
    | Exception_Info f => exact absurd rfl (ne f)
    | Instruction_Ended v => exact h7 v a
    | Exception_Taken v => exact h8 v a

theorem prethrows_of {h : Error Exception → PM Exception σ α}
    (h1 : ∀ a, h .assertionFailed a = some (.error .assertionFailed, a))
    (h2 : ∀ a, h .unmatchedCase a = some (.error .unmatchedCase, a))
    (h3 : ∀ b a, h (.executionEnded b) a = some (.error (.executionEnded b), a))
    (h4 : ∀ a, h .uninitializedRead a = some (.error .uninitializedRead, a))
    (h5 : ∀ a, h .operandTypeMismatch a = some (.error .operandTypeMismatch, a))
    (h6 : ∀ m a, h (.externalFailure m) a = some (.error (.externalFailure m), a))
    (h7 : ∀ v a, h (.raised (.Instruction_Ended v)) a =
      some (.error (.raised (.Instruction_Ended v)), a))
    (h8 : ∀ v a, h (.raised (.Exception_Taken v)) a =
      some (.error (.raised (.Exception_Taken v)), a)) :
    PRethrows h := by
  intro e ne a
  cases e with
  | assertionFailed => exact h1 a
  | unmatchedCase => exact h2 a
  | executionEnded b => exact h3 b a
  | uninitializedRead => exact h4 a
  | operandTypeMismatch => exact h5 a
  | externalFailure m => exact h6 m a
  | raised v =>
    cases v with
    | Exception_Info f => exact absurd rfl (ne f)
    | Instruction_Ended v => exact h7 v a
    | Exception_Taken v => exact h8 v a

/-! ## Handlers of other vectors -/

/-- `x` fails from every state with the frame's controls, keeps the controls, and raises a page
fault only in user mode with a clean context. A handler meets this on a raise of another vector,
which may come from a state not in user mode. -/
def FRel (E : Param) (x : M ε σ α) : Prop :=
  ∀ a : X86.State σ, ctl E a = E.c →
    (∃ e, (x a).1 = .error e) ∧ ctl E (x a).2 = E.c ∧ Raised (x a).1 (x a).2

def PFRel (E : Param) (x : PM ε σ α) : Prop :=
  ∀ a : X86.State σ, ctl E a = E.c → ∀ p, x a = some p →
    (∃ e, p.1 = .error e) ∧ ctl E p.2 = E.c ∧ Raised p.1 p.2

theorem frel_err {x : M ε σ α} (e : Error ε) (he : ¬ IsPFErr e) (h : ∀ a, x a = (.error e, a)) :
    FRel E x := by
  intro a hc
  rw [h a]
  exact ⟨⟨e, rfl⟩, hc, raised_npf he a⟩

theorem pfrel_err {x : PM ε σ α} (e : Error ε) (he : ¬ IsPFErr e)
    (h : ∀ a, x a = some (.error e, a)) : PFRel E x := by
  intro a hc p hp
  rw [h a] at hp
  cases hp
  exact ⟨⟨e, rfl⟩, hc, raised_npf he a⟩

theorem frel_bind {r t : Flags} {x : M ε σ α} {k : α → M ε σ β}
    (hx : SRel E r t x) (hr : r.user = false) (hk : ∀ v, FRel E (k v)) : FRel E (x >>= k) := by
  intro a hc
  have post := hx r a (Flags.le_refl r) ⟨hc, fun h => absurd (hr.symm.trans h) (by decide)⟩
  rw [run_bind]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  cases ra with
  | error e => exact ⟨⟨e, rfl⟩, post.1.1, post.2⟩
  | ok v => exact hk v a' post.1.1

theorem pfrel_bind {r t : Flags} {x : PM ε σ α} {k : α → PM ε σ β}
    (hx : PRel E r t x) (hr : r.user = false) (hk : ∀ v, PFRel E (k v)) : PFRel E (x >>= k) := by
  intro a hc p hp
  have out := hx r a (Flags.le_refl r) ⟨hc, fun h => absurd (hr.symm.trans h) (by decide)⟩
  rw [prun_bind] at hp
  rcases ha : x a with _ | ⟨ra, a'⟩
  · rw [ha] at hp; cases hp
  rw [ha] at out hp
  cases ra with
  | error e =>
    simp only [Option.bind] at hp
    cases hp
    exact ⟨⟨e, rfl⟩, out.1.1, out.2⟩
  | ok v =>
    simp only [Option.bind] at hp
    exact hk v a' out.1.1 p hp

theorem frel_ite {c : Prop} [inst : Decidable c] {x y : M ε σ α} (hx : FRel E x) (hy : FRel E y) :
    FRel E (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

/-- A `try`: on a raised page fault the handler starts in user mode with a clean context, and so
on any raise where the body keeps user mode; on another raise it fails (`FRel`); it rethrows
every other error. -/
theorem tryCatch_rel_gen {r1 r2 t1 t2 : Flags} {x : M Exception σ α}
    {h : Error Exception → M Exception σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ f, SRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hf : ∀ f, (f.vector == 14) = false → ∀ F, Flags.le r1 F → (errF F t1).user = false →
      FRel E (h (.raised (.Exception_Info f))))
    (hn : Rethrows h) (h1 : Flags.leb r2 (raiseF r1) = true) :
    SRel E r1 (tryFlags t1 t2) (tryCatch x h) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_try]
  rcases ha : x a with ⟨ra, a'⟩
  rw [ha] at post
  cases ra with
  | ok v =>
    exact ⟨post.1.mono (Flags.union_mono (Flags.le_refl F) (tryFlags_left t1 t2)), raised_ok _ _⟩
  | error e =>
    simp only
    by_cases hi : ∃ f, e = .raised (.Exception_Info f)
    · obtain ⟨f, rfl⟩ := hi
      by_cases ku : (f.vector == 14) = true ∨ (errF F t1).user = true
      · have u : User a' := by
          rcases ku with hv | ku
          · exact post.2 (isPF_raised hv)
          · exact post.1.2 ku
        have inv' : Inv E (raiseF F) a' := ⟨post.1.1, fun _ => u⟩
        obtain ⟨p2, r2'⟩ := hh f (raiseF F) a'
          (Flags.le_trans (Flags.le_of_leb h1) (raiseF_le le)) inv'
        exact ⟨p2.mono (okF_le _ (tryFlags_right F t1 t2) (errF_try_right F t1 t2)), r2'⟩
      · have hv : (f.vector == 14) = false := by
          cases hb : (f.vector == 14)
          · rfl
          · exact absurd (Or.inl hb) ku
        obtain ⟨⟨e', he'⟩, hc', hr'⟩ := hf f hv F le (Bool.eq_false_iff.mpr (fun k => ku (Or.inr k))) a' post.1.1
        refine ⟨⟨hc', fun hu => ?_⟩, hr'⟩
        rw [he'] at hu
        exact absurd (Or.inr (errF_try_user F t1 t2 hu)) ku
    · rw [hn e (fun f h => hi ⟨f, h⟩) a']
      exact ⟨post.1.mono (errF_try_left F t1 t2), post.2⟩

theorem ptryCatch_rel_gen {r1 r2 t1 t2 : Flags} {x : PM Exception σ α}
    {h : Error Exception → PM Exception σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ f, PRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hf : ∀ f, (f.vector == 14) = false → ∀ F, Flags.le r1 F → (errF F t1).user = false →
      PFRel E (h (.raised (.Exception_Info f))))
    (hn : PRethrows h) (h1 : Flags.leb r2 (raiseF r1) = true) :
    PRel E r1 (tryFlags t1 t2) (tryCatch x h) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | ok v =>
    exact ⟨Inv.mono out.1 (Flags.union_mono (Flags.le_refl F) (tryFlags_left t1 t2)), raised_ok _ _⟩
  | error e =>
    simp only [Option.bind]
    by_cases hi : ∃ f, e = .raised (.Exception_Info f)
    · obtain ⟨f, rfl⟩ := hi
      by_cases ku : (f.vector == 14) = true ∨ (errF F t1).user = true
      · have u : User a' := by
          rcases ku with hv | ku
          · exact out.2 (isPF_raised hv)
          · exact out.1.2 ku
        have inv' : Inv E (raiseF F) a' := ⟨out.1.1, fun _ => u⟩
        exact (hh f (raiseF F) a' (Flags.le_trans (Flags.le_of_leb h1) (raiseF_le le)) inv').mono
          (tryFlags_right F t1 t2) (errF_try_right F t1 t2)
      · have hv : (f.vector == 14) = false := by
          cases hb : (f.vector == 14)
          · rfl
          · exact absurd (Or.inl hb) ku
        rcases hha : h (.raised (.Exception_Info f)) a' with _ | ⟨rb, b⟩
        · trivial
        · obtain ⟨⟨e', he'⟩, hc', hr'⟩ := hf f hv F le (Bool.eq_false_iff.mpr (fun k => ku (Or.inr k))) a' out.1.1 _ hha
          refine ⟨⟨hc', fun hu => ?_⟩, hr'⟩
          simp only at he'
          subst he'
          exact absurd (Or.inr (errF_try_user F t1 t2 hu)) ku
    · rw [hn e (fun f h => hi ⟨f, h⟩) a']
      exact ⟨out.1.mono (errF_try_left F t1 t2), out.2⟩

theorem tryCatch_rel {r1 r2 t1 t2 : Flags} {x : M Exception σ α}
    {h : Error Exception → M Exception σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ f, SRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hf : ∀ f, (f.vector == 14) = false → FRel E (h (.raised (.Exception_Info f))))
    (hn : Rethrows h) (h1 : Flags.leb r2 (raiseF r1) = true) :
    SRel E r1 (tryFlags t1 t2) (tryCatch x h) :=
  tryCatch_rel_gen hx hh (fun f hv _ _ _ => hf f hv) hn h1

theorem ptryCatch_rel {r1 r2 t1 t2 : Flags} {x : PM Exception σ α}
    {h : Error Exception → PM Exception σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ f, PRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hf : ∀ f, (f.vector == 14) = false → PFRel E (h (.raised (.Exception_Info f))))
    (hn : PRethrows h) (h1 : Flags.leb r2 (raiseF r1) = true) :
    PRel E r1 (tryFlags t1 t2) (tryCatch x h) :=
  ptryCatch_rel_gen hx hh (fun f hv _ _ _ => hf f hv) hn h1

/-- A `try` whose body needs user mode and keeps it, also when it raises: the handler starts in
user mode on every raised exception record. -/
theorem tryCatch_rel_u {r1 r2 t1 t2 : Flags} {x : M Exception σ α}
    {h : Error Exception → M Exception σ α} (hx : SRel E r1 t1 x)
    (hh : ∀ f, SRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hn : Rethrows h) (h1 : Flags.leb r2 (raiseF r1) = true)
    (hu : r1.user = true) (hk : t1.user = false) :
    SRel E r1 (tryFlags t1 t2) (tryCatch x h) :=
  tryCatch_rel_gen hx hh
    (fun _ _ _ le e => absurd ((errF_user (le.2.2 hu) hk).symm.trans e) (by decide)) hn h1

theorem ptryCatch_rel_u {r1 r2 t1 t2 : Flags} {x : PM Exception σ α}
    {h : Error Exception → PM Exception σ α} (hx : PRel E r1 t1 x)
    (hh : ∀ f, PRel E r2 t2 (h (.raised (.Exception_Info f))))
    (hn : PRethrows h) (h1 : Flags.leb r2 (raiseF r1) = true)
    (hu : r1.user = true) (hk : t1.user = false) :
    PRel E r1 (tryFlags t1 t2) (tryCatch x h) :=
  ptryCatch_rel_gen hx hh
    (fun _ _ _ le e => absurd ((errF_user (le.2.2 hu) hk).symm.trans e) (by decide)) hn h1

/-! ## Reads -/

/-- A read of the processor: its controls are the frame's. -/
theorem get_bind {r t : Flags} {k : X86.State σ → M ε σ β}
    (hk : ∀ a, SRel E r t (k (fixC E a))) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : M ε σ (X86.State σ)) >>= k) a = k a a := by rw [run_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a F a le inv

theorem pget_bind {r t : Flags} {k : X86.State σ → PM ε σ β}
    (hk : ∀ a, PRel E r t (k (fixC E a))) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : PM ε σ (X86.State σ)) >>= k) a = k a a := by rw [prun_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a F a le inv

/-- A read in user mode: the continuation may use that the processor read was in user mode. -/
theorem get_bind_u {r t : Flags} {k : X86.State σ → M ε σ β} (hr : r.user = true)
    (hk : ∀ a, User a → SRel E r t (k (fixC E a))) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : M ε σ (X86.State σ)) >>= k) a = k a a := by rw [run_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a (inv.2 (le.2.2 hr)) F a le inv

theorem pget_bind_u {r t : Flags} {k : X86.State σ → PM ε σ β} (hr : r.user = true)
    (hk : ∀ a, User a → PRel E r t (k (fixC E a))) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ((get : PM ε σ (X86.State σ)) >>= k) a = k a a := by rw [prun_bind]; rfl
  have e : k a = k (fixC E a) := by rw [fix_eq E a inv.1]
  rw [run, e]
  exact hk a (inv.2 (le.2.2 hr)) F a le inv

theorem get_bind_user {r t : Flags} {k k' : X86.State σ → M ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : SRel E r t ((get : M ε σ (X86.State σ)) >>= k')) :
    SRel E r t ((get : M ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ∀ (k : X86.State σ → M ε σ β), ((get : M ε σ (X86.State σ)) >>= k) a = k a a :=
    fun k => by rw [run_bind]; rfl
  have ua := inv.2 (le.2.2 hr)
  have := h F a le inv
  rw [run] at this ⊢
  rw [hk a ua.1 ua.2.1]
  exact this

theorem pget_bind_user {r t : Flags} {k k' : X86.State σ → PM ε σ β}
    (hk : ∀ a, a.CPL = 3 → a.Current_Event = .No_Event → k a = k' a) (hr : r.user = true)
    (h : PRel E r t ((get : PM ε σ (X86.State σ)) >>= k')) :
    PRel E r t ((get : PM ε σ (X86.State σ)) >>= k) := by
  intro F a le inv
  have run : ∀ (k : X86.State σ → PM ε σ β), ((get : PM ε σ (X86.State σ)) >>= k) a = k a a :=
    fun k => by rw [prun_bind]; rfl
  have ua := inv.2 (le.2.2 hr)
  have := h F a le inv
  rw [run] at this ⊢
  rw [hk a ua.1 ua.2.1]
  exact this

/-! ## Updates -/

/-- An update keeps user mode, unless `b`. -/
def Keeps (b : Bool) (f : X86.State σ → X86.State σ) : Prop :=
  if b then True else ∀ a, User a → User (f a)

theorem Keeps.keep {f : X86.State σ → X86.State σ} (h : ∀ a, User a → User (f a)) :
    Keeps false f := h

theorem Keeps.change {f : X86.State σ → X86.State σ} : Keeps true f := trivial

/-- An update that leaves the controls at the frame's values. -/
theorem modify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hctl : ∀ a, ctl E (f (fixC E a)) = E.c) (hu : Keeps wu f) :
    SRel E Flags.none ⟨wn, wc, wu⟩ (modify f : M ε σ PUnit) := by
  intro F a _ inv
  have run : (modify f : M ε σ PUnit) a = (.ok ⟨⟩, f a) := rfl
  rw [run]
  refine ⟨⟨?_, ?_⟩, raised_ok _ _⟩
  · have := hctl a
    rw [fix_eq E a inv.1] at this
    exact this
  · intro u
    cases wu
    · have k : ∀ a, User a → User (f a) := hu
      exact k a (inv.2 (by simpa [Flags.union, okF] using u))
    · simp [Flags.union, okF] at u

theorem pmodify_rel {f : X86.State σ → X86.State σ} (wn wc wu : Bool)
    (hctl : ∀ a, ctl E (f (fixC E a)) = E.c) (hu : Keeps wu f) :
    PRel E Flags.none ⟨wn, wc, wu⟩ (modify f : PM ε σ PUnit) := by
  intro F a le inv
  exact (modify_rel (E := E) (ε := ε) wn wc wu hctl hu) F a le inv

/-! ## Branches -/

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

/-! ## Error maps and lifts -/

/-- `Error.widen` raises nothing. -/
theorem widen_nr (e : Error Empty) (_ : isRaised e = false) :
    isRaised (Error.widen e : Error ε) = false := by
  cases e with
  | raised v => exact nomatch v
  | _ => rfl

theorem isRaised_empty (e : Error Empty) : isRaised e = false := by
  cases e with
  | raised v => exact nomatch v
  | _ => rfl

/-- `Error.widen` makes no page fault. -/
theorem widen_pf (e : Error Empty) (h : IsPFErr (Error.widen e : Error ε)) : IsPFErr e :=
  absurd h.isRaised (by rw [widen_nr e (isRaised_empty e)]; decide)

/-- The page faults of a mapped result come from page faults. -/
theorem raised_mapError {ε' : Type} {f : Error ε → Error ε'}
    (hf : ∀ e, IsPFErr (f e) → IsPFErr e)
    {r : Except (Error ε) α} {a : X86.State σ} (h : Raised r a) : Raised (r.mapError f) a := by
  intro hp
  cases r with
  | ok _ => exact hp.elim
  | error e0 => exact h (hf e0 hp)

theorem adapt_rel {ε' : Type} {r t : Flags} {x : M ε σ α} (f : Error ε → Error ε')
    (hf : ∀ e, IsPFErr (f e) → IsPFErr e)
    (hx : SRel E r t x) : SRel E r t (ExceptT.adapt f x : M ε' σ α) := by
  intro F a le inv
  have post := hx F a le inv
  rw [run_adapt]
  refine ⟨?_, raised_mapError hf post.2⟩
  cases h : (x a).1 <;> rw [h] at post <;> exact post.1

theorem padapt_rel {ε' : Type} {r t : Flags} {x : PM ε σ α} (f : Error ε → Error ε')
    (hf : ∀ e, IsPFErr (f e) → IsPFErr e)
    (hx : PRel E r t x) : PRel E r t (ExceptT.adapt f x : PM ε' σ α) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_adapt]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  refine ⟨?_, raised_mapError (r := ra) hf out.2⟩
  cases ra <;> exact out.1

theorem liftTotal_rel {r t : Flags} {x : M ε σ α} (hx : SRel E r t x) :
    PRel E r t (liftTotal x) := by
  intro F a le inv
  exact hx F a le inv

/-! ## Loops -/

theorem forIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → M ε σ (ForInStep β)} (hf : ∀ a b, SRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    SRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact ⟨inv.mono (Flags.loop_zero F t), raised_ok _ _⟩
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, run_bind]
    have post := hf x init F a le inv
    rcases ha : f x init a with ⟨ra, a'⟩
    rw [ha] at post
    cases ra with
    | error e => exact ⟨post.1.mono (errF_loop F t), post.2⟩
    | ok step =>
      cases step with
      | done v => exact ⟨post.1.mono (Flags.loop_done F t), raised_ok _ _⟩
      | yield v =>
        obtain ⟨p, rs⟩ := ih v (F.union t) a' (Flags.need hn le) post.1
        exact ⟨p.mono (okF_le _ (Flags.loop_step F t) (errF_loop_step F t)), rs⟩

theorem pforIn_rel {γ : Type} {r t : Flags} (xs : List γ) (init : β)
    {f : γ → β → PM ε σ (ForInStep β)} (hf : ∀ a b, PRel E r t (f a b))
    (hn : Flags.needb r r t = true) :
    PRel E r t.loop (forIn xs init f) := by
  induction xs generalizing init with
  | nil =>
    intro F a _ inv
    exact ⟨Inv.mono inv (Flags.loop_zero F t), raised_ok _ _⟩
  | cons x xs ih =>
    intro F a le inv
    rw [List.forIn_cons, prun_bind]
    have out := hf x init F a le inv
    rcases ha : f x init a with _ | ⟨ra, a'⟩
    · trivial
    rw [ha] at out
    cases ra with
    | error e => exact ⟨out.1.mono (errF_loop F t), out.2⟩
    | ok step =>
      simp only [Option.bind]
      cases step with
      | done v => exact ⟨Inv.mono out.1 (Flags.loop_done F t), raised_ok _ _⟩
      | yield v =>
        exact (ih v (F.union t) a' (Flags.need hn le) out.1).mono (Flags.loop_step F t)
          (errF_loop_step F t)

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

theorem ploop_rel {r t : Flags} (init : β) {body : Unit → β → PM ε σ (ForInStep β)}
    (hb : ∀ b, PRel E r t (body () b)) (hn : Flags.needb r r t = true) :
    PRel E r t.loop (X86.Runtime.PartialLoop.forIn init body) := by
  have adm : admissible (fun g : β → PM ε σ β => ∀ i, PRel E r t.loop (g i)) := by
    apply admissible_pi; intro i
    apply admissible_pi; intro F
    apply admissible_pi; intro a
    apply admissible_pi; intro _
    apply admissible_pi; intro _
    exact Frame.admissible_one (Q := POut E (F.union t.loop) (errF F t.loop)) i a trivial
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
  | error e => exact ⟨out.1.mono (errF_loop F t), out.2⟩
  | ok step =>
    simp only [Option.bind]
    cases step with
    | done v => exact ⟨Inv.mono out.1 (Flags.loop_done F t), raised_ok _ _⟩
    | yield v =>
      exact (ih v (F.union t) a' (Flags.need hn le) out.1).mono (Flags.loop_step F t)
        (errF_loop_step F t)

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
    (fun _ (h : γ2 → γ3 → PM ε σ β) => POut E (F.union t) (errF F t) (h y z a)) x
    (admissible_apply (β := fun _ : γ2 => γ3 → PM ε σ β)
      (fun _ (h : γ3 → PM ε σ β) => POut E (F.union t) (errF F t) (h z a)) y
      (Frame.admissible_one (Q := POut E (F.union t) (errF F t)) z a trivial))

end Loops

theorem srel_of_user_eq {x y : M ε σ α} {r t : Flags}
    (hr : r.user = true) (h : ∀ c : X86.State σ, c.CPL = 3 → x c = y c)
    (hy : SRel E r t y) : SRel E r t x := by
  intro F a le inv
  rw [h a (inv.2 (le.2.2 hr)).1]
  exact hy F a le inv

/-- A computation that, at every state with the frame's controls, returns `v` and changes
nothing. The walker proves `h` by `Eq.refl`, checked by the kernel only, for helpers that the
frame's controls make dead (the breakpoint checks under `DR7`). -/
theorem srel_of_noop {x : M ε σ α} (v : α)
    (h : ∀ a : X86.State σ, x (fixC E a) = (.ok v, fixC E a)) :
    SRel E Flags.none Flags.none x := by
  intro F a _ inv
  have e := h a
  rw [fix_eq E a inv.1] at e
  rw [e]
  exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩

/-- A computation that, at every state with the frame's controls, returns `v` and changes
nothing, followed by `k`: only `k v` runs. The walker proves `hx` by `Eq.refl`, checked by the
kernel only, for helpers whose value the frame's controls fix (`Current_Mode` under `P1`). -/
theorem bind_const {r t : Flags} {x : M ε σ α} {k : α → M ε σ β} (v : α)
    (hx : ∀ a : X86.State σ, x (fixC E a) = (.ok v, fixC E a)) (hk : SRel E r t (k v)) :
    SRel E r t (x >>= k) := by
  intro F a le inv
  have e := hx a
  rw [fix_eq E a inv.1] at e
  rw [run_bind, e]
  exact hk F a le inv

/-! ## Delivery in trap frames -/

/-- What a delivery establishes in a trap frame whose predicate is "trapped on a page fault": it
may trap the task with a page fault only where it may deliver one (`deliverReq`'s CR2 bit). -/
def trapDeliverT (ev : X86.Helpers.Vectored_Event_Type) (v : Int) : Flags :=
  ⟨false, false, (deliverReq ev v).cr2⟩

theorem trapDeliverT_ne (ev : X86.Helpers.Vectored_Event_Type) (v : Int)
    (h : ¬ v = X86.Helpers.PF_Exception) : Flags.weakerb Flags.none (trapDeliverT ev v) = true := by
  cases ev <;> simp [trapDeliverT, deliverReq, Flags.weakerb, Flags.none, h]

end LinuxUserProofs.Generated.Ctx
