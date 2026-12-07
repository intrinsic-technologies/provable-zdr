import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry

/-! Optional static reachability predicate (`ReachClosed`) and call-stack
    continuation reachability (`FrameReach`).

    For ordinary functions (`reach f = fun _ => True`), `reachClosed_true`
    discharges the reachability obligation trivially with zero per-block work.
    For partial-reachability functions (such as `printf_core`, whose reachable
    prefix stops at an unlifted jump-table `.cut` block), `reachClosed_of_check`
    discharges static closure over the reachable subset in one kernel check.
-/

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Every local branch target or call/syscall continuation of `tr` lies in `R`. -/
def ReachTerm (R : Nat → Prop) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Prop
  | .br ⟨.local k, _⟩ => R k
  | .br _ => True
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .local k => R k | _ => True) ∧
      (match e₂.target with | .local k => R k | _ => True)
  | .switchBr _ cases =>
      ∀ p ∈ cases, match p.2.target with | .local k => R k | _ => True
  | .call _ cont =>
      match cont.target with | .local k => R k | _ => True
  | .switchCall _ _ cont =>
      match cont.target with | .local k => R k | _ => True
  | .ret _ _ => True

/-- Every reachable transfer of a block body stays inside `R` (a `.cut` op is
    immediately stuck, so no later terminator can fire). -/
def ReachBody (R : Nat → Prop) : {n : Nat} → Body KernelData n → Prop
  | _, .letOp op _ next => if isCutOp op then True else ReachBody R next
  | _, .terminate tr => ReachTerm R tr

/-- Static reachability closure of `R` on a lifted function `F`: the entry block
    is in `R`, and every local target / continuation of every block in `R` stays
    in `R`. -/
def ReachClosed (F : Func KernelData) (R : Nat → Prop) : Prop :=
  R F.entry ∧ ∀ b, R b → ∀ body, F.blocks b = some body → ReachBody R body

/-- Every nested interior call frame above `outer` records a statically
    reachable continuation block. -/
inductive FrameReach (reach : Sym → Nat → Prop) (outer : List (Frame KernelData)) :
    List (Frame KernelData) → Prop where
  | root : FrameReach reach outer outer
  | call {f k pc stack} (cont : reach f k) (prior : FrameReach reach outer stack) :
      FrameReach reach outer (.call f k pc :: stack)

theorem FrameReach.top {reach outer f k pc stack}
    (h : FrameReach reach outer (.call f k pc :: stack))
    (nested : outer.length < (.call f k pc :: stack).length) :
    reach f k ∧ FrameReach reach outer stack := by
  cases h with
  | root => exact False.elim ((Nat.lt_irrefl _) nested)
  | call hk rest => exact ⟨hk, rest⟩

/-! ## Trivial closure for `fun _ => True` -/

theorem reachTerm_true {n : Nat} (tr : Terminator Target Target.sig Reg.count n) :
    ReachTerm (fun _ => True) tr := by
  cases tr with
  | br e => obtain ⟨lbl, _⟩ := e; cases lbl <;> trivial
  | condBr _ e₁ e₂ =>
    simp only [ReachTerm]
    refine ⟨?_, ?_⟩
    · cases e₁.target <;> trivial
    · cases e₂.target <;> trivial
  | switchBr _ cases =>
    intro p _
    cases p.2.target <;> trivial
  | call _ cont =>
    simp only [ReachTerm]
    cases cont.target <;> trivial
  | switchCall _ _ cont =>
    simp only [ReachTerm]
    cases cont.target <;> trivial
  | ret _ _ => trivial

theorem reachBody_true {n : Nat} (body : Body KernelData n) :
    ReachBody (fun _ => True) body := by
  induction body with
  | letOp op _ next ih =>
    simp only [ReachBody]
    split
    · trivial
    · exact ih
  | terminate tr => exact reachTerm_true tr

theorem reachClosed_true (F : Func KernelData) : ReachClosed F (fun _ => True) :=
  ⟨trivial, fun _ _ body _ => reachBody_true body⟩

/-! ## Execution lemmas for `ReachBody` -/

theorem ReachBody.append {R : Nat → Prop} {n m : Nat}
    {ops : Ops (OpOn KernelData) n m} {tail : Body KernelData m}
    (h : ReachBody R (ops.append tail))
    {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData}
    (ran : ops.eval (dialect cm) v k = some (w, u)) :
    ReachBody R tail := by
  induction ops generalizing k with
  | nil => exact h
  | letOp op operands next ih =>
    cases op with
    | cut p => simp [Ops.eval, dialect, OpOn.eval] at ran
    | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
      simp only [Ops.append, ReachBody, isCutOp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Ops.eval] at ran
      split at ran
      · exact ih h ran
      · cases ran

/-- Any non-stuck local jump produced by evaluating a `ReachBody R` targets a
    block in `R`. -/
theorem ReachBody.eval_local {R : Nat → Prop} {n : Nat} {body : Body KernelData n}
    (h : ReachBody R body) {cm : CodeMap} {v : Values Value n} {k : KernelData}
    {b' : Nat} {args : Values Value Reg.count} {m' : KernelData}
    (heval : body.eval (dialect cm) v k = .jump ⟨.local b', args, m'⟩) : R b' := by
  induction body generalizing k with
  | letOp op operands next ih =>
    cases op with
    | cut p => simp [Block.eval, dialect, OpOn.eval] at heval
    | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
      simp only [ReachBody, isCutOp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Block.eval] at heval
      split at heval
      · exact ih h heval
      · cases heval
  | terminate tr =>
    cases tr with
    | br e =>
      obtain ⟨lbl, ea⟩ := e
      cases lbl with
      | «local» b0 =>
        simp only [Block.eval, Terminator.eval, Edge.eval] at heval
        cases heval
        exact h
      | _ => simp [Block.eval, Terminator.eval, Edge.eval] at heval
    | condBr c e₁ e₂ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · obtain ⟨l₁, _⟩ := e₁
        cases l₁ with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval; exact h.1
        | _ => simp [Edge.eval] at heval
      · obtain ⟨l₂, _⟩ := e₂
        cases l₂ with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval; exact h.2
        | _ => simp [Edge.eval] at heval
    | switchBr i cases =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · rename_i edge hl
        have hmem := h _ (mem_of_lookup_edge hl)
        obtain ⟨lbl, _⟩ := edge
        cases lbl with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval; exact hmem
        | _ => simp [Edge.eval] at heval
      · cases heval
    | call _ _ => simp [Block.eval, Terminator.eval] at heval
    | switchCall _ cases _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | ret _ _ => simp [Block.eval, Terminator.eval] at heval

/-- Any call or syscall continuation produced by evaluating a `ReachBody R`
    targets a block in `R`. -/
theorem ReachBody.eval_call {R : Nat → Prop} {n : Nat} {body : Body KernelData n}
    (h : ReachBody R body) {cm : CodeMap} {v : Values Value n} {k : KernelData}
    {loc : CFG.Location Value KernelData Target Target.sig}
    {cont : CFG.StackFrame Value Target Target.sig Reg.count} {b' : Nat}
    (heval : body.eval (dialect cm) v k = .call loc cont) (htgt : cont.target = .local b') :
    R b' := by
  induction body generalizing k with
  | letOp op operands next ih =>
    cases op with
    | cut p => simp [Block.eval, dialect, OpOn.eval] at heval
    | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
      simp only [ReachBody, isCutOp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Block.eval] at heval
      split at heval
      · exact ih h heval
      · cases heval
  | terminate tr =>
    cases tr with
    | br _ => simp [Block.eval, Terminator.eval] at heval
    | condBr _ _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | switchBr _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | call callee fr =>
      simp only [Block.eval, Terminator.eval] at heval
      cases heval
      change fr.target = .local b' at htgt
      change (match fr.target with | .local k => R k | _ => True) at h
      rw [htgt] at h
      exact h
    | switchCall _ cases fr =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · cases heval
        change fr.target = .local b' at htgt
        change (match fr.target with | .local k => R k | _ => True) at h
        rw [htgt] at h
        exact h
      · cases heval
    | ret _ _ => simp [Block.eval, Terminator.eval] at heval

/-! ## Decidable checker for `ReachClosed` -/

def reachTermBool (inR : Nat → Bool) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.local k, _⟩ => inR k
  | .br _ => true
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .local k => inR k | _ => true) &&
      (match e₂.target with | .local k => inR k | _ => true)
  | .switchBr _ cases =>
      cases.all fun p => match p.2.target with | .local k => inR k | _ => true
  | .call _ cont =>
      match cont.target with | .local k => inR k | _ => true
  | .switchCall _ _ cont =>
      match cont.target with | .local k => inR k | _ => true
  | .ret _ _ => true

def reachBodyBool (inR : Nat → Bool) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp op _ next => if isCutOp op then true else reachBodyBool inR next
  | _, .terminate tr => reachTermBool inR tr

theorem reachTermBool_sound {inR : Nat → Bool} {n : Nat}
    {tr : Terminator Target Target.sig Reg.count n}
    (h : reachTermBool inR tr = true) : ReachTerm (fun k => inR k = true) tr := by
  cases tr with
  | br e =>
    obtain ⟨lbl, _⟩ := e
    cases lbl with
    | «local» k => exact h
    | _ => trivial
  | condBr _ e₁ e₂ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [ReachTerm]
    refine ⟨?_, ?_⟩
    · cases ht : e₁.target <;> simp [ht] at h1 ⊢; exact h1
    · cases ht : e₂.target <;> simp [ht] at h2 ⊢; exact h2
  | switchBr _ cases =>
    intro p hp
    have hmem := List.all_eq_true.mp h p hp
    cases ht : p.2.target <;> simp [ht] at hmem ⊢
    exact hmem
  | call _ cont =>
    simp only [ReachTerm]
    cases ht : cont.target <;> simp [reachTermBool, ht] at h ⊢
    exact h
  | switchCall _ _ cont =>
    simp only [ReachTerm]
    cases ht : cont.target <;> simp [reachTermBool, ht] at h ⊢
    exact h
  | ret _ _ => trivial

theorem reachBodyBool_sound {inR : Nat → Bool} {n : Nat}
    {body : Body KernelData n} (h : reachBodyBool inR body = true) :
    ReachBody (fun k => inR k = true) body := by
  induction body with
  | letOp op _ next ih =>
    simp only [reachBodyBool] at h
    simp only [ReachBody]
    split at h
    · rename_i hcut; simp [hcut]
    · rename_i hcut; simp [hcut]; exact ih h
  | terminate tr => exact reachTermBool_sound h

/-- Check `ReachClosed F (fun b => inR b = true)` over all block indices `< nblocks`
    assuming `F.blocks b = none` for `nblocks ≤ b`. -/
noncomputable def reachClosedCheck (F : Func KernelData) (inR : Nat → Bool) (nblocks : Nat) : Bool :=
  inR F.entry &&
  (List.range nblocks).all fun b =>
    if inR b then
      match F.blocks b with
      | none => true
      | some body => reachBodyBool inR body
    else true

theorem reachClosed_of_check {F : Func KernelData} {inR : Nat → Bool} {nblocks : Nat}
    (past : ∀ b, nblocks ≤ b → F.blocks b = none)
    (h : reachClosedCheck F inR nblocks = true) :
    ReachClosed F (fun b => inR b = true) := by
  obtain ⟨hentry, hall⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hentry, ?_⟩
  intro b hb body hbody
  have hlt : b < nblocks := Nat.lt_of_not_ge fun hge => by
    rw [past b hge] at hbody; cases hbody
  have hmem := List.all_eq_true.mp hall b (List.mem_range.mpr hlt)
  simp only [hb, ↓reduceIte, hbody] at hmem
  exact reachBodyBool_sound hmem

end ProvableZdr.Mallocng.ScratchDepth.Interior
