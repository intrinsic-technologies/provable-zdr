import LinuxUserProofs.VM.CallContract
import X86Proofs.VM.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Whether an operation is an unlifted `.cut` (always stuck). -/
def isCutOp {σ : Type} {a : Nat} : OpOn σ a → Bool
  | .cut _ => true
  | _ => false

/-- A block terminator that never returns, never leaves the current function,
    and never performs a `syscall`: it only branches locally inside `S`, traps,
    or gets stuck on a closed/empty switch. -/
def DeadTerm (S : Nat → Prop) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Prop
  | .br ⟨.local k, _⟩ => S k
  | .condBr _ ⟨.local k₁, _⟩ ⟨.local k₂, _⟩ => S k₁ ∧ S k₂
  | .switchBr _ cases => ∀ p ∈ cases, ∃ k, p.2.target = .local k ∧ S k
  | .call ⟨.trap, _⟩ ⟨.local _, _, _, _⟩ => True
  | _ => False

/-- A residual block body that either hits `.cut` (immediately stuck) or runs
    ordinary operations down to a `DeadTerm S`. -/
def DeadBody (S : Nat → Prop) : {n : Nat} → Body KernelData n → Prop
  | _, .letOp op _ next => if isCutOp op then True else DeadBody S next
  | _, .terminate tr => DeadTerm S tr

/-- After skipping the first `c` leading `.letOp`s (the non-terminal
    instructions of a block), the remaining body satisfies `DeadBody S`.
    Skipping `((F.counts b).dropLast).sum` ensures that a `.cut` in the block's
    last instruction survives `InstrsOn.drop k` for every `k`. -/
def DeadAfter (S : Nat → Prop) : Nat → {n : Nat} → Body KernelData n → Prop
  | 0, _, body => DeadBody S body
  | c + 1, _, .letOp _ _ next => DeadAfter S c next
  | _ + 1, _, .terminate _ => False

/-- A closed set of dead blocks of `F`. Every block in `S` (including multi-op
    blocks, conditional branches, `.cut` blocks, empty/closed switches, traps,
    and dead cycles) stays inside `S`, traps, or gets stuck, and therefore
    cannot begin or continue any returning `CallSteps` walk. -/
def DeadSet (F : Func KernelData) (S : Nat → Prop) : Prop :=
  ∀ b, S b → ∀ body, F.blocks b = some body →
    DeadAfter S ((F.counts b).dropLast.sum) body

/-- A block belonging to some closed `DeadSet` of `F`. Its generated entry map
    can omit RSP, and it cannot begin or continue any returning `CallSteps` walk. -/
def DeadBlock (F : Func KernelData) (b : Nat) : Prop :=
  ∃ S, DeadSet F S ∧ S b

/-! ## Structural lemmas -/

theorem DeadTerm.mono {S T : Nat → Prop} (h : ∀ k, S k → T k) {n : Nat}
    {tr : Terminator Target Target.sig Reg.count n} (ht : DeadTerm S tr) :
    DeadTerm T tr := by
  cases tr with
  | br e =>
    obtain ⟨lbl, args⟩ := e
    cases lbl with
    | «local» k => exact h k ht
    | _ => exact ht
  | condBr c e₁ e₂ =>
    obtain ⟨l₁, a₁⟩ := e₁
    obtain ⟨l₂, a₂⟩ := e₂
    cases l₁ with
    | «local» k₁ =>
      cases l₂ with
      | «local» k₂ => exact ⟨h k₁ ht.1, h k₂ ht.2⟩
      | _ => exact ht
    | _ => exact ht
  | switchBr i cases =>
    intro p hp
    obtain ⟨k, hlbl, hk⟩ := ht p hp
    exact ⟨k, hlbl, h k hk⟩
  | call callee cont =>
    obtain ⟨lbl, args⟩ := callee
    obtain ⟨tgt, kept, arity, guard⟩ := cont
    cases lbl <;> cases tgt <;> exact ht
  | switchCall _ _ _ => exact ht
  | ret _ _ => exact ht

theorem DeadBody.mono {S T : Nat → Prop} (h : ∀ k, S k → T k) {n : Nat}
    {body : Body KernelData n} (hb : DeadBody S body) : DeadBody T body := by
  induction body with
  | letOp op operands next ih =>
    simp only [DeadBody] at hb ⊢
    split at hb
    · rename_i hcut; simp [hcut]
    · rename_i hcut; simp [hcut]; exact ih hb
  | terminate tr => exact DeadTerm.mono h hb

theorem DeadAfter.mono {S T : Nat → Prop} (h : ∀ k, S k → T k) {c n : Nat}
    {body : Body KernelData n} (ha : DeadAfter S c body) : DeadAfter T c body := by
  induction c generalizing n body with
  | zero => exact DeadBody.mono h ha
  | succ c ih =>
    cases body with
    | letOp op operands next => exact ih ha
    | terminate tr => exact ha.elim

theorem DeadAfter.toBody {S : Nat → Prop} {c n : Nat}
    {body : Body KernelData n} (ha : DeadAfter S c body) : DeadBody S body := by
  induction c generalizing n body with
  | zero => exact ha
  | succ c ih =>
    cases body with
    | letOp op operands next =>
      simp only [DeadBody]
      split
      · exact trivial
      · exact ih ha
    | terminate tr => exact ha.elim

theorem DeadAfter.append {S : Nat → Prop} {n m c : Nat}
    (ops : Ops (OpOn KernelData) n m) (body : Body KernelData m) :
    DeadAfter S (ops.length + c) (ops.append body) ↔ DeadAfter S c body := by
  induction ops with
  | nil => simp [Ops.length, Ops.append]
  | letOp op operands next ih =>
    simp only [Ops.length, Ops.append]
    rw [show next.length + 1 + c = (next.length + c) + 1 by omega]
    exact ih body

theorem DeadAfter.drop_toBody {S : Nat → Prop} {n : Nat}
    {is : InstrsOn KernelData Target Target.sig n}
    (ha : DeadAfter S (is.counts.dropLast.sum) is.block) (k : Nat) :
    DeadBody S (is.drop k).2.block := by
  induction is generalizing k with
  | last map addr bytes left body =>
    cases k <;> exact ha
  | cons map addr bytes ops rest ih =>
    have hne : rest.counts ≠ [] := rest.counts_ne_nil
    have hdrop : (ops.length :: rest.counts).dropLast = ops.length :: rest.counts.dropLast := by
      cases hc : rest.counts with
      | nil => exact absurd hc hne
      | cons _ _ => rfl
    have hsum : (InstrsOn.cons map addr bytes ops rest).counts.dropLast.sum =
        ops.length + rest.counts.dropLast.sum := by
      change (ops.length :: rest.counts).dropLast.sum = _
      rw [hdrop, List.sum_cons]
    cases k with
    | zero =>
      exact DeadAfter.toBody ha
    | succ k =>
      rw [hsum] at ha
      have hrest : DeadAfter S (rest.counts.dropLast.sum) rest.block :=
        (DeadAfter.append ops rest.block).mp ha
      exact ih hrest k

theorem DeadAfter.not_sysArgs {S : Nat → Prop} {c n : Nat}
    {body : Body KernelData n} {ps : List Nat}
    (ha : DeadAfter S c body) (hsys : Body.sysArgs body = some ps) : False := by
  cases body with
  | letOp _ _ _ => simp [Body.sysArgs] at hsys
  | terminate tr =>
    cases c with
    | zero =>
      cases tr with
      | call callee cont =>
        obtain ⟨lbl, args⟩ := callee
        cases lbl <;> simp [Body.sysArgs] at hsys
        exact ha
      | _ => simp [Body.sysArgs] at hsys
    | succ c => exact ha

/-! ## Execution lemmas -/

theorem DeadBody.advance {S : Nat → Prop} {cm : CodeMap} {n : Nat}
    {body : Body KernelData n} (dead : DeadBody S body)
    {count : Nat} {scope : Values Value n} {m : KernelData}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (h : body.advance (dialect cm) count scope m = some cur) :
    DeadBody S cur.body := by
  induction count generalizing n body scope m with
  | zero =>
    cases h
    exact dead
  | succ count ih =>
    cases body with
    | terminate tr =>
      cases h
      exact dead
    | letOp op operands next =>
      cases op with
      | cut p =>
        simp [Block.advance, dialect, OpOn.eval] at h
      | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
        simp only [DeadBody, isCutOp, Bool.false_eq_true, ↓reduceIte] at dead
        simp only [Block.advance] at h
        split at h
        · exact ih dead h
        · cases h

theorem DeadBody.eval_cases {S : Nat → Prop} {n : Nat} {body : Body KernelData n}
    (dead : DeadBody S body) (cm : CodeMap) (scope : Values Value n) (m : KernelData) :
    body.eval (dialect cm) scope m = .stuck ∨
    (∃ k args m', S k ∧ body.eval (dialect cm) scope m = .jump ⟨.local k, args, m'⟩) ∨
    (∃ args m' fr, body.eval (dialect cm) scope m = .call ⟨.trap, args, m'⟩ fr) := by
  induction body generalizing m with
  | letOp op operands next ih =>
    cases op with
    | cut p =>
      left
      simp [Block.eval, dialect, OpOn.eval]
    | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
      simp only [DeadBody, isCutOp, Bool.false_eq_true, ↓reduceIte] at dead
      simp only [Block.eval]
      split
      · exact ih dead _ _
      · exact .inl rfl
  | terminate tr =>
    cases tr with
    | br e =>
      obtain ⟨lbl, args⟩ := e
      cases lbl with
      | «local» k =>
        exact .inr (.inl ⟨k, scope.select args, m, dead, rfl⟩)
      | _ => exact dead.elim
    | condBr c e₁ e₂ =>
      obtain ⟨l₁, a₁⟩ := e₁
      obtain ⟨l₂, a₂⟩ := e₂
      cases l₁ with
      | «local» k₁ =>
        cases l₂ with
        | «local» k₂ =>
          simp only [Block.eval, Terminator.eval]
          split
          · exact .inr (.inl ⟨k₁, scope.select a₁, m, dead.1, rfl⟩)
          · exact .inr (.inl ⟨k₂, scope.select a₂, m, dead.2, rfl⟩)
        | _ => exact dead.elim
      | _ => exact dead.elim
    | switchBr i cases =>
      simp only [Block.eval, Terminator.eval]
      split
      · rename_i edge he
        obtain ⟨k, hlbl, hk⟩ := dead _ (mem_of_lookup_edge he)
        obtain ⟨lbl, args⟩ := edge
        dsimp only at hlbl
        subst hlbl
        exact .inr (.inl ⟨k, scope.select args, m, hk, rfl⟩)
      · exact .inl rfl
    | call callee cont =>
      obtain ⟨lbl, args⟩ := callee
      obtain ⟨tgt, kept, arity, guard⟩ := cont
      cases lbl with
      | trap =>
        cases tgt with
        | «local» k =>
          exact .inr (.inr ⟨scope.select args, m, _, rfl⟩)
        | _ => exact dead.elim
      | _ => exact dead.elim
    | switchCall _ _ _ => exact dead.elim
    | ret _ _ => exact dead.elim

/-! ## Main non-walk theorems -/

/-- No returning `CallSteps` walk can start from any point (including mid-block
    or inside a cycle) of a closed `DeadSet F S`. -/
theorem DeadSet.noWalk_body {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {F : Func KernelData} {S : Nat → Prop} {f : Sym}
    (dead : DeadSet F S) (func : img.func f = some F)
    {α : Type} {tid obs keep} {Q : List α → Thread KernelData → Prop}
    (returns : ∀ acc u, Q acc u → ∃ s o, ReturnThread img s o u)
    {n acc t} (walk : CallSteps L tid obs keep Q n acc t) :
    t.fn = f → S t.label → DeadBody S t.cursor.body → False := by
  induction walk with
  | @stop _ acc t post =>
    intro _ _ hbody
    obtain ⟨s, o, F', _, _, _, hfin⟩ := returns acc t post
    rcases hbody.eval_cases img.code t.cursor.scope t.cursor.store with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
      exact nomatch (h.symm.trans hfin)
  | @step _ acc t u hstep _ ih =>
    intro hfn hS hbody
    have hF : img.func t.fn = some F := hfn ▸ func
    by_cases hl : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside hF hl] at hstep
      split at hstep
      · rename_i cur hadv
        cases hstep
        exact ih hfn hS (hbody.advance hadv)
      · exact nomatch hstep
    · rw [Thread.step_last hF hl] at hstep
      rcases hbody.eval_cases img.code t.cursor.scope t.cursor.store with h | ⟨k, args, m', hk, h⟩ | ⟨args, m', fr, h⟩
      · rw [Cursor.finish, h, Thread.transfer_stuck] at hstep
        exact nomatch hstep
      · rw [Cursor.finish, h, Thread.transfer_jump_local] at hstep
        obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
        obtain rfl := Option.some.inj (hF'.symm.trans hF)
        exact ih hfn hk (DeadAfter.toBody (dead k hk body' hb'))
      · rw [Cursor.finish, h] at hstep
        obtain ⟨tgt, kept, arity, guard⟩ := fr
        cases tgt <;> simp [Thread.transfer] at hstep
  | @call _ acc t args m f' F' site cont s P keep hstep hsite ready reply _ _ =>
    intro hfn hS hbody
    have hF : img.func t.fn = some F := hfn ▸ func
    by_cases hl : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside hF hl] at hstep
      split at hstep <;> exact nomatch hstep
    · rw [Thread.step_last hF hl] at hstep
      rcases hbody.eval_cases img.code t.cursor.scope t.cursor.store with h | ⟨k, args', m', _, h⟩ | ⟨args', m', fr, h⟩
      · rw [Cursor.finish, h, Thread.transfer_stuck] at hstep
        exact nomatch hstep
      · rw [Cursor.finish, h, Thread.transfer_jump_local] at hstep
        exact Thread.Outcome.ofOption_ne_kernel hstep
      · rw [Cursor.finish, h] at hstep
        obtain ⟨tgt, kept, arity, guard⟩ := fr
        cases tgt with
        | «local» k =>
          rw [Thread.transfer_call_trap] at hstep
          cases hstep
          obtain rfl := Option.some.inj (hsite.func.symm.trans hF)
          obtain ⟨_, body', hb', hsys⟩ := hsite.block
          exact (dead t.label hS body' hb').not_sysArgs hsys
        | _ =>
          simp [Thread.transfer] at hstep

/-- A dead block cannot begin any invocation suffix whose endpoint returns. -/
theorem DeadBlock.noWalk {img : Image KernelData} {K : Knows} {L : Lifting img K} {F f b}
    (dead : DeadBlock F b) (func : img.func f = some F)
    {α : Type} {tid obs keep} {Q : List α → Thread KernelData → Prop}
    (returns : ∀ acc t, Q acc t → ∃ s o, ReturnThread img s o t)
    {n acc args m stack t} (enter : Thread.enter img f b args m stack = some t) :
    ¬CallSteps L tid obs keep Q n acc t := by
  intro walk
  obtain ⟨S, hS, hb⟩ := dead
  obtain ⟨F', body, hF', hbody, rfl⟩ := Thread.enter_eq_some enter
  obtain rfl := Option.some.inj (hF'.symm.trans func)
  exact hS.noWalk_body func returns walk rfl hb (DeadAfter.toBody (hS b hb body hbody))

/-- Mid-block specialization for `Usable.permits_of_walk`: works at any
    instruction index without requiring `(F.counts b).length = 1`. -/
theorem DeadBlock.noWalk_of_threadAt {img : Image KernelData}
    {G : Image.Instrs engineMachine img} {e root t s}
    (dead : DeadBlock e.func t.label) (atCursor : ThreadAt G root t s)
    (found : img.entry t.fn = some e)
    {α : Type} {tid obs keep} {Q : List α → Thread KernelData → Prop}
    (returns : ∀ acc u, Q acc u → ∃ stack o, ReturnThread img stack o u)
    {n acc} (walk : CallSteps G.lifting tid obs keep Q n acc t) : False := by
  obtain ⟨S, hS, hmem⟩ := dead
  obtain ⟨e', found', ⟨whole, hb⟩, is, _, hdrop, hbody, _⟩ := atCursor
  obtain rfl := Option.some.inj (found.symm.trans found')
  have hblock := ((G.fn t.fn e found).block t.label whole hb).block
  have hcounts := ((G.fn t.fn e found).block t.label whole hb).counts
  have hafter : DeadAfter S (((G.fn t.fn e found).instrs t.label).counts.dropLast.sum)
      ((G.fn t.fn e found).instrs t.label).block := by
    rw [hblock, hcounts]
    exact hS t.label hmem whole hb
  have hdropBody : DeadBody S (((G.fn t.fn e found).instrs t.label).drop t.index).2.block :=
    hafter.drop_toBody t.index
  have heq := congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n => DeadBody S p.2.block) hdrop
  dsimp only at heq
  have hcur : DeadBody S t.cursor.body := by
    rw [hbody]
    exact heq.mp hdropBody
  exact hS.noWalk_body (Image.func_of_entry found) returns walk rfl hmem hcur

/-! ## Backwards-compatible trap and jump constructors -/

theorem DeadBlock.trap {F : Func KernelData} {b k}
    (args : Vector (Fin Reg.count) Reg.count)
    (one : (F.counts b).length = 1)
    (block : F.blocks b = some (.terminate (.call ⟨.trap, args⟩
      {target := .local k, kept := #v[], arity := rfl, guard := none}))) :
    DeadBlock F b := by
  refine ⟨(· = b), ?_, rfl⟩
  intro x hx body hbx
  subst hx
  obtain rfl := Option.some.inj (hbx.symm.trans block)
  have hdl : (F.counts x).dropLast = [] := by
    cases hc : F.counts x with
    | nil => rw [hc] at one; contradiction
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rw [hc] at one; simp at one
  rw [hdl, List.sum_nil]
  exact trivial

theorem DeadBlock.jump {F : Func KernelData} {b k}
    (args : Vector (Fin Reg.count) Reg.count)
    (one : (F.counts b).length = 1)
    (block : F.blocks b = some (.terminate (.br ⟨.local k, args⟩)))
    (target : DeadBlock F k) : DeadBlock F b := by
  obtain ⟨S, hS, hk⟩ := target
  refine ⟨fun x => x = b ∨ S x, ?_, .inl rfl⟩
  intro x hx body hbx
  rcases hx with rfl | hx
  · obtain rfl := Option.some.inj (hbx.symm.trans block)
    have hdl : (F.counts x).dropLast = [] := by
      cases hc : F.counts x with
      | nil => rw [hc] at one; contradiction
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ _ => rw [hc] at one; simp at one
    rw [hdl, List.sum_nil]
    exact .inr hk
  · exact DeadAfter.mono (fun _ => .inr) (hS x hx body hbx)

/-! ## Decidable checker for closed dead-block lists -/

def deadTermBool (inS : Nat → Bool) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.local k, _⟩ => inS k
  | .condBr _ ⟨.local k₁, _⟩ ⟨.local k₂, _⟩ => inS k₁ && inS k₂
  | .switchBr _ cases => cases.all fun p =>
      match p.2.target with
      | .local k => inS k
      | _ => false
  | .call ⟨.trap, _⟩ ⟨.local _, _, _, _⟩ => true
  | _ => false

def deadBodyBool (inS : Nat → Bool) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp op _ next => if isCutOp op then true else deadBodyBool inS next
  | _, .terminate tr => deadTermBool inS tr

def deadAfterBool (inS : Nat → Bool) : Nat → {n : Nat} → Body KernelData n → Bool
  | 0, _, body => deadBodyBool inS body
  | c + 1, _, .letOp _ _ next => deadAfterBool inS c next
  | _ + 1, _, .terminate _ => false

theorem deadTermBool_sound {inS : Nat → Bool} {n : Nat}
    {tr : Terminator Target Target.sig Reg.count n}
    (h : deadTermBool inS tr = true) : DeadTerm (fun k => inS k = true) tr := by
  cases tr with
  | br e =>
    obtain ⟨lbl, args⟩ := e
    cases lbl with
    | «local» k => exact h
    | _ => exact nomatch h
  | condBr c e₁ e₂ =>
    obtain ⟨l₁, a₁⟩ := e₁
    obtain ⟨l₂, a₂⟩ := e₂
    cases l₁ with
    | «local» k₁ =>
      cases l₂ with
      | «local» k₂ => exact Bool.and_eq_true_iff.mp h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | switchBr i cases =>
    intro p hp
    have hmem := List.all_eq_true.mp h p hp
    cases ht : p.2.target with
    | «local» k =>
      rw [ht] at hmem
      exact ⟨k, rfl, hmem⟩
    | _ =>
      rw [ht] at hmem
      exact nomatch hmem
  | call callee cont =>
    obtain ⟨lbl, args⟩ := callee
    obtain ⟨tgt, kept, arity, guard⟩ := cont
    cases lbl with
    | trap =>
      cases tgt with
      | «local» k => exact trivial
      | _ => exact nomatch h
    | _ => exact nomatch h
  | switchCall _ _ _ => exact nomatch h
  | ret _ _ => exact nomatch h

theorem deadBodyBool_sound {inS : Nat → Bool} {n : Nat}
    {body : Body KernelData n} (h : deadBodyBool inS body = true) :
    DeadBody (fun k => inS k = true) body := by
  induction body with
  | letOp op operands next ih =>
    simp only [deadBodyBool] at h
    simp only [DeadBody]
    split at h
    · rename_i hcut; simp [hcut]
    · rename_i hcut; simp [hcut]; exact ih h
  | terminate tr => exact deadTermBool_sound h

theorem deadAfterBool_sound {inS : Nat → Bool} {c n : Nat}
    {body : Body KernelData n} (h : deadAfterBool inS c body = true) :
    DeadAfter (fun k => inS k = true) c body := by
  induction c generalizing n body with
  | zero => exact deadBodyBool_sound h
  | succ c ih =>
    cases body with
    | letOp op operands next => exact ih h
    | terminate tr => exact nomatch h

/-- Check that every block in `blocks` closes under `deadAfterBool` inside `blocks`. -/
noncomputable def deadListCheck (F : Func KernelData) (blocks : List Nat) : Bool :=
  blocks.all fun b =>
    match F.blocks b with
    | none => true
    | some body => deadAfterBool (fun k => blocks.contains k) ((F.counts b).dropLast.sum) body

/-- Construct `DeadSet F (fun k => blocks.contains k = true)` from a single
    kernel-reducible `deadListCheck F blocks = true` witness. -/
theorem deadSet_of_list {F : Func KernelData} {blocks : List Nat}
    (h : deadListCheck F blocks = true) :
    DeadSet F (fun k => blocks.contains k = true) := by
  intro b hb body hbody
  have hmem : b ∈ blocks := List.contains_iff_mem.mp hb
  have hall := List.all_eq_true.mp h b hmem
  rw [hbody] at hall
  exact deadAfterBool_sound hall

/-- Construct `DeadBlock F b` for any `b ∈ blocks` from a single
    `deadListCheck F blocks = true` witness. -/
theorem deadBlock_of_list {F : Func KernelData} {blocks : List Nat}
    (h : deadListCheck F blocks = true) {b : Nat} (hb : blocks.contains b = true) :
    DeadBlock F b :=
  ⟨fun k => blocks.contains k = true, deadSet_of_list h, hb⟩

/-- Combine an entry-map RSP liveness check with a single `deadListCheck`
    witness, avoiding per-block case splits for functions with many dead blocks. -/
theorem live_or_dead_of_list {F : Func KernelData} {live : Nat → Nat} {n : Nat}
    {blocks : List Nat}
    (hdead : deadListCheck F blocks = true)
    (hcheck : ∀ i : Fin n, (4, 4) ∈ entryMap (live i.val) ∨ blocks.contains i.val = true)
    {b : Nat} (hb : b < n) :
    (4, 4) ∈ entryMap (live b) ∨ DeadBlock F b :=
  match hcheck ⟨b, hb⟩ with
  | .inl h => .inl h
  | .inr h => .inr (deadBlock_of_list hdead h)

end ProvableZdr.Mallocng.ScratchDepth.Interior
