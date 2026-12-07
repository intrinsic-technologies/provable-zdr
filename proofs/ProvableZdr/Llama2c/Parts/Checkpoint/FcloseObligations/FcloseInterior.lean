import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
import ProvableZdr.Llama2c.Musl.Stdio.FcloseTimer
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRelease
import ProvableZdr.Llama2c.Musl.Stdio.FcloseNull
import ProvableZdr.Llama2c.Musl.Stdio.FcloseFree
import ProvableZdr.Llama2c.Musl.Stdio.FcloseStart
import ProvableZdr.Llama2c.Musl.Stdio.CloseTimerCall
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.Cleanup.FreeLog
import ProvableZdr.Llama2c.Main.Cleanup.Receipts
import ProvableZdr.Llama2c.Calls.HeapStatics
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeBound
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeWrapperIdentity
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeInteriorPC

/-! # Physical interior walk and receipt discharge for `fclose`

Tracks an execution of `fclose` from entry `ds` to its first matching outer RET
`finish = (ds ++ q) ++ [.run i]` through its linear stages:

1. `toClose`: `fclose` b0 → b1 → `fflush` → b2 → `__stdio_close` b0..b2 (`SYS_close`).
2. `pendingClose`: awaiting the `SYS_close` reply (`Close.timerSpec`).
3. `closeTail`: `__stdio_close` b3..RET back to `fclose` b3.
4. `toNullFree`: `fclose` b3 → b4 → b12 → `__unlist_locked_file` → b13 →
   `__ofl_lock` → b14..b19 (unlink) → `__ofl_unlock` → b20 → `free(NULL)` b0.
5. `atNullFreeEntry` / `inNullFreeBody`: 4-instruction `free(NULL)`
   (`free` b0 → `__libc_free` b0 → b38 → RET `fclose` b21), tracked with `FreeLog`.
6. `toFileFree`: `fclose` b21 → `free(fp)` b0.
7. `inFileFree`: nested `free(fp)` interior, tracked with `free_firstRetPost`,
   `free_stackBound`, `free_wrapperIdentity`, `free_interiorPC`, and `FreeLog`.
8. `afterFileFree`: `fclose` b22 → b5 → RET into `outer`.

Exports:
- `fclose_retOutside`: `OutsideHeap l (ds ++ p) ∧ ¬ HeapEntry l (ds ++ p)` at
  `fclose`'s first matching outer RET (closes `CallObligations.retOutside` in `checkpointFcloseObligations`).
- `fcloseWalkOutcome`: produces `H'`, `HeapPost`, `HeapAt l finish H'`, and
  `BudgetAt l .weights H'` at `finish = (ds ++ q) ++ [.run i]` (used in `afterFclose`).
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup
open Mallocng ScratchDepth ScratchDepth.Interior
open Img Musl.Stdio Musl.Stdio.Interior Musl.Stdio.FopenFcloseHandoff Llama2c.Calls
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. `NonHeapSteps` and closed `calleeWorld` (18 non-`fclose`, non-`free` callees) -/

inductive NonHeapSteps : Nat → Thread KernelData → Thread KernelData → Prop where
  | zero (t : Thread KernelData) : NonHeapSteps 0 t t
  | succ {n : Nat} {t u v : Thread KernelData}
      (safe : t.fn ≠ "malloc" ∧ t.fn ≠ "free")
      (step : t.step image = .next u)
      (rest : NonHeapSteps n u v) :
      NonHeapSteps (n + 1) t v

theorem NonHeapSteps.trans {n m : Nat} {t u v : Thread KernelData}
    (h1 : NonHeapSteps n t u) (h2 : NonHeapSteps m u v) : NonHeapSteps (n + m) t v := by
  induction h1 with
  | zero _ => simpa using h2
  | succ safe st _ ih =>
    simpa [Nat.succ_add] using NonHeapSteps.succ safe st (ih h2)

theorem NonHeapSteps.append {n : Nat} {t u : Thread KernelData}
    (h : NonHeapSteps n t u) (s : List (Frame KernelData)) :
    NonHeapSteps n (t.withStack (t.stack ++ s)) (u.withStack (u.stack ++ s)) := by
  induction h with
  | zero _ => exact .zero _
  | succ safe st _ ih =>
    exact .succ safe (Thread.step_append_next st s) ih

theorem NonHeapSteps.toStepsN {n : Nat} {t u : Thread KernelData}
    (h : NonHeapSteps n t u) : StepsN image n t u := by
  induction h with
  | zero t => exact .zero t
  | succ _ st _ ih => exact .succ st ih

private theorem fcloseBlockSafe {i b v m s} :
    (Fclose.block i b v m s).fn ≠ "malloc" ∧ (Fclose.block i b v m s).fn ≠ "free" := by
  change "fclose" ≠ "malloc" ∧ "fclose" ≠ "free"; decide

private theorem freeLookup : image.func "free" = some (Fn.free.ir place_free) :=
  FileHeap.publicLookup true

private theorem ofOption_ne_done {o : CFG.Output Value KernelData Reg.count}
    {opt : Option (Thread KernelData)} : Thread.Outcome.ofOption opt ≠ .done o := by
  cases opt <;> simp [Thread.Outcome.ofOption]

private theorem returnThread_of_done {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count}
    (hdone : t.step image = .done o) :
    ReturnThread image [] o t := by
  unfold Thread.step at hdone
  cases hF : image.func t.fn with
  | none => rw [hF] at hdone; cases hdone
  | some F =>
    rw [hF] at hdone; dsimp only at hdone
    split at hdone
    · cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] <;>
        (rw [hadv] at hdone; cases hdone)
    · rename_i hlast
      cases hcf : t.cursor.finish (dialect image.code) with
      | returned o' =>
        rw [hcf] at hdone; simp only [Thread.transfer] at hdone
        cases hstk : t.stack with
        | nil =>
          rw [hstk] at hdone; simp only [Thread.ret, Thread.Outcome.done.injEq] at hdone
          subst hdone
          exact ⟨F, hF, hlast, hstk, hcf⟩
        | cons fr rest =>
          rw [hstk] at hdone
          cases fr with
          | call f' b' exp =>
            rw [Thread.ret_call] at hdone; split at hdone
            · exact (ofOption_ne_done hdone).elim
            · cases hdone
          | restorer =>
            simp only [Thread.ret] at hdone
            cases htag : o'.tag with
            | none => simp only [htag] at hdone; cases hdone
            | some tag => simp only [htag] at hdone; exact (ofOption_ne_done hdone).elim
          | signal _ => simp only [Thread.ret] at hdone; cases hdone
      | jump e =>
        rw [hcf] at hdone; obtain ⟨tgt, _⟩ := e
        cases tgt <;> simp only [Thread.transfer] at hdone
        all_goals first
          | cases hdone
          | exact (ofOption_ne_done hdone).elim
          | (cases h : Frame.innermostSignal t.stack <;> (rw [h] at hdone; cases hdone))
      | call e c =>
        rw [hcf] at hdone; obtain ⟨tgt, _⟩ := e; obtain ⟨ctgt, _⟩ := c
        cases tgt <;> cases ctgt <;> simp only [Thread.transfer] at hdone
        all_goals first | cases hdone | exact (ofOption_ne_done hdone).elim
      | stuck => rw [hcf] at hdone; cases hdone

private theorem nonHeapSteps_of_singleBlock {F : Func KernelData} {n : Nat} {t u : Thread KernelData}
    (safe : t.fn ≠ "malloc" ∧ t.fn ≠ "free") (hF : image.func t.fn = some F)
    (walk : StepsN image n t u) (hle : n ≤ max 1 ((F.counts t.label).length - t.index)) :
    NonHeapSteps n t u := by
  induction walk with
  | zero t => exact .zero t
  | @succ m t v w step rest ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hst := step
      rw [Thread.step_inside hF hlt] at hst
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none => rw [hadv] at hst; cases hst
      | some c =>
        rw [hadv] at hst; cases hst
        exact .succ safe step (ih safe hF (by dsimp only; omega))
    · have hm0 : m = 0 := by omega
      subst hm0
      cases rest with
      | zero _ => exact .succ safe step (.zero _)

private theorem block_eval_advance {n} {body : Body KernelData n} {code : UserProcess.CodeMap}
    {count : Nat} {scope : Values Value n} {m : KernelData} {c}
    (hadv : body.advance (dialect code) count scope m = some c) :
    c.body.eval (dialect code) c.scope c.store = body.eval (dialect code) scope m := by
  induction count generalizing n body scope m with
  | zero => cases hadv; rfl
  | succ count ih =>
    cases body with
    | terminate => cases hadv; rfl
    | letOp op args tail =>
      simp only [Block.advance, Block.eval, dialect_eval] at hadv ⊢
      cases hev : op.eval code (scope.select args) m with
      | none => simp only [hev] at hadv; cases hadv
      | some p =>
        cases p with
        | mk val st =>
          simp only [hev] at hadv ⊢
          exact ih hadv

private theorem blockStep_of_advance {t : Thread KernelData} {count : Nat} {c}
    (hadv : t.cursor.advance (dialect image.code) count = some c) :
    ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep image = t.blockStep image := by
  unfold Thread.blockStep
  have hfin : c.finish (dialect image.code) = t.cursor.finish (dialect image.code) :=
    block_eval_advance hadv
  simp only [hfin]

private theorem singleBlock_of_done {F : Func KernelData} {k : Nat} {t u : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count}
    (hF : image.func t.fn = some F)
    (walk : StepsN image k t u) (hle : k ≤ (F.counts t.label).length - t.index)
    (hb : t.blockStep image = .done o) :
    (t.fn ≠ "malloc" ∧ t.fn ≠ "free" → NonHeapSteps k t u) ∧ u.fn = t.fn := by
  induction walk with
  | zero t => exact ⟨fun _ => .zero t, rfl⟩
  | @succ m t v w step rest ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hst := step
      rw [Thread.step_inside hF hlt] at hst
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none => rw [hadv] at hst; cases hst
      | some c =>
        rw [hadv] at hst; cases hst
        have hb' : ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep image = .done o :=
          (blockStep_of_advance hadv).trans hb
        obtain ⟨hnhs, hfn⟩ := ih hF (by dsimp only; omega) hb'
        exact ⟨fun safe => .succ safe step (hnhs safe), hfn⟩
    · have hlast : t.step image = .done o := by
        rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF, hb]
      rw [hlast] at step; cases step

theorem nonHeapSteps_of_blockStep {F : Func KernelData} {t u : Thread KernelData}
    (safe : t.fn ≠ "malloc" ∧ t.fn ≠ "free")
    (hF : image.func t.fn = some F)
    (hb : t.blockStep image = .next u) :
    ∃ k, 0 < k ∧ NonHeapSteps k t u :=
  ⟨max 1 ((F.counts t.label).length - t.index), by omega,
    nonHeapSteps_of_singleBlock safe hF (StepsN.of_blockStep hF hb) (Nat.le_refl _)⟩

private theorem nonHeapSteps_of_blockStep_done {F : Func KernelData}
    {o : CFG.Output Value KernelData Reg.count} {t : Thread KernelData}
    (safe : t.fn ≠ "malloc" ∧ t.fn ≠ "free") (_hstk : t.stack = [])
    (hF : image.func t.fn = some F) (hb : t.blockStep image = .done o) :
    ∃ k u, NonHeapSteps k t u ∧ ReturnThread image [] o u ∧ u.fn = t.fn := by
  obtain ⟨k, u, hk, walk, hu⟩ := stepsN_blockStep t hF
  have huDone : u.step image = .done o := hu.trans hb
  obtain ⟨hnhs, hfn⟩ := singleBlock_of_done hF walk hk hb
  exact ⟨k, u, hnhs safe, returnThread_of_done huDone, hfn⟩

/-! ### Closed-world checker for `calleeWorld` -/

private def edgeInWorld (P : Sym → Nat → Bool) (f : Sym) {n : Nat}
    (e : Edge Target Target.sig n) : Bool :=
  match e.target with
  | .local b => P f b
  | .fn g => P g 0
  | .sys => true
  | .trap => true
  | _ => false

private def bodyInWorld (P : Sym → Nat → Bool) (f : Sym) : ∀ {n : Nat}, Body KernelData n → Bool
  | _, .letOp _ _ next => bodyInWorld P f next
  | _, .terminate (.br e) => edgeInWorld P f e
  | _, .terminate (.condBr _ u v) => edgeInWorld P f u && edgeInWorld P f v
  | _, .terminate (.switchBr _ cs) => cs.all (fun item => edgeInWorld P f item.2)
  | _, .terminate (.call e c) =>
      match e.target with
      | .sys | .trap => true
      | _ => edgeInWorld P f e && (match c.target with | .local b => P f b | _ => false)
  | _, .terminate (.switchCall _ cs c) =>
      cs.all (fun item => edgeInWorld P f item.2) &&
        (match c.target with | .local b => P f b | _ => false)
  | _, .terminate (.ret _ _) => true

private def WorldFrames (P : Sym → Nat → Bool) : List (Frame KernelData) → Prop
  | [] => True
  | .call f b _ :: rest => P f b = true ∧ WorldFrames P rest
  | _ => False

private def WorldOk (P : Sym → Nat → Bool) (t : Thread KernelData) : Prop :=
  P t.fn t.label = true ∧ WorldFrames P t.stack ∧ bodyInWorld P t.fn t.cursor.body = true

private theorem world_enter {P : Sym → Nat → Bool} {f b v m s u}
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hp : P f b = true) (hfr : WorldFrames P s)
    (hen : Thread.enter image f b v m s = some u) :
    WorldOk P u := by
  obtain ⟨e, he⟩ : ∃ e, image.entry f = some e := by
    unfold Thread.enter at hen
    cases hf : image.func f with
    | none => rw [hf] at hen; contradiction
    | some F =>
      obtain ⟨e, h1, _⟩ := Image.func_eq_some hf
      exact ⟨e, h1⟩
  have hf : image.func f = some e.func := Image.func_of_entry he
  rw [Thread.enter_of_func hf] at hen
  cases hb : e.func.blocks b with
  | none => rw [hb] at hen; contradiction
  | some body =>
    rw [hb] at hen; cases hen
    exact ⟨hp, hfr, hclosed hp he hb⟩

private theorem world_enterFn {P : Sym → Nat → Bool} {g v m s u}
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    (hp : P g 0 = true) (hfr : WorldFrames P s)
    (hen : Thread.enterFn image g v m s = some u) :
    WorldOk P u := by
  unfold Thread.enterFn at hen
  cases hf : image.func g with
  | none => rw [hf] at hen; contradiction
  | some F =>
    simp only [hf] at hen
    obtain ⟨e, he, rfl⟩ := Image.func_eq_some hf
    have h0 := hEntry0 hp he
    rw [h0] at hen
    exact world_enter hclosed hp hfr hen

private theorem mem_of_list_lookup {α β : Type} [BEq α] {k : α} {v : β} {l : List (α × β)}
    (h : List.lookup k l = some v) : ∃ k', (k', v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨hd.1, .head _⟩
    · obtain ⟨k', hm⟩ := ih h
      exact ⟨k', .tail _ hm⟩

private theorem world_transfer {P : Sym → Nat → Bool} {f b s} {u : Thread KernelData}
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    (hfr : WorldFrames P s)
    {n : Nat} {body : Body KernelData n} {v : Values Value n} {m : KernelData}
    (hok : bodyInWorld P f body = true)
    (hnext : Thread.transfer image f b s (body.eval (dialect image.code) v m) = .next u) :
    WorldOk P u := by
  induction body generalizing m with
  | letOp op args next ih =>
    simp only [Block.eval, dialect] at hnext
    split at hnext
    · exact ih hok hnext
    · contradiction
  | terminate term =>
    cases term with
    | br e =>
      simp only [Block.eval, Terminator.eval] at hnext
      obtain ⟨tgt, args⟩ := e
      cases tgt with
      | «local» k =>
        simp only [Edge.eval, Thread.transfer] at hnext
        cases hen : Thread.enter image f k _ m s with
        | none => rw [hen] at hnext; contradiction
        | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hok hfr hen
      | fn g =>
        simp only [Edge.eval, Thread.transfer] at hnext
        cases hen : Thread.enterFn image g _ m s with
        | none => rw [hen] at hnext; contradiction
        | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 hok hfr hen
      | sys | trap | dyn | sigreturn =>
        simp [bodyInWorld, edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
    | condBr c e1 e2 =>
      simp only [bodyInWorld, Bool.and_eq_true] at hok
      simp only [Block.eval, Terminator.eval] at hnext
      split at hnext
      · obtain ⟨tgt, args⟩ := e1
        cases tgt with
        | «local» k =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enter image f k _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hok.1 hfr hen
        | fn g =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enterFn image g _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 hok.1 hfr hen
        | sys | trap | dyn | sigreturn =>
          simp [edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
      · obtain ⟨tgt, args⟩ := e2
        cases tgt with
        | «local» k =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enter image f k _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hok.2 hfr hen
        | fn g =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enterFn image g _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 hok.2 hfr hen
        | sys | trap | dyn | sigreturn =>
          simp [edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
    | switchBr c cs =>
      simp only [bodyInWorld, List.all_eq_true] at hok
      simp only [Block.eval, Terminator.eval] at hnext
      cases hfind : List.lookup ((dialect (σ := KernelData) image.code).key v[c]) cs with
      | none => rw [hfind] at hnext; contradiction
      | some edge =>
        rw [hfind] at hnext
        obtain ⟨k', hm⟩ := mem_of_list_lookup hfind
        have heOk := hok (k', edge) hm
        obtain ⟨tgt, args⟩ := edge
        cases tgt with
        | «local» k =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enter image f k _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed heOk hfr hen
        | fn g =>
          simp only [Edge.eval, Thread.transfer] at hnext
          cases hen : Thread.enterFn image g _ m s with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 heOk hfr hen
        | sys | trap | dyn | sigreturn =>
          simp [edgeInWorld] at heOk; try (simp [Edge.eval, Thread.transfer] at hnext)
    | call e c =>
      simp only [Block.eval, Terminator.eval] at hnext
      obtain ⟨tgt, args⟩ := e
      cases tgt with
      | sys | trap =>
        cases hct : c.target <;> simp [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
      | «local» k =>
        simp only [bodyInWorld, edgeInWorld, Bool.and_eq_true] at hok
        cases hct : c.target with
        | «local» contB =>
          rw [hct] at hok
          simp only [Edge.eval, Cont.eval, hct, Thread.transfer] at hnext
          cases hen : Thread.enter image f k _ m (.call f contB (c.guard.map (v[·])) :: s) with
          | none => rw [hen] at hnext; contradiction
          | some t' =>
            rw [hen] at hnext; cases hnext
            exact world_enter hclosed hok.1 (show WorldFrames P (.call f contB _ :: s) from ⟨hok.2, hfr⟩) hen
        | _ => rw [hct] at hok; simp at hok
      | fn g =>
        simp only [bodyInWorld, edgeInWorld, Bool.and_eq_true] at hok
        cases hct : c.target with
        | «local» contB =>
          rw [hct] at hok
          simp only [Edge.eval, Cont.eval, hct, Thread.transfer] at hnext
          cases hen : Thread.enterFn image g _ m (.call f contB (c.guard.map (v[·])) :: s) with
          | none => rw [hen] at hnext; contradiction
          | some t' =>
            rw [hen] at hnext; cases hnext
            exact world_enterFn hclosed hEntry0 hok.1 (show WorldFrames P (.call f contB _ :: s) from ⟨hok.2, hfr⟩) hen
        | _ => rw [hct] at hok; simp at hok
      | dyn | sigreturn => simp [bodyInWorld, edgeInWorld] at hok
    | switchCall c cs cont =>
      simp only [bodyInWorld, Bool.and_eq_true, List.all_eq_true] at hok
      simp only [Block.eval, Terminator.eval] at hnext
      cases hfind : List.lookup ((dialect (σ := KernelData) image.code).key v[c]) cs with
      | none => rw [hfind] at hnext; contradiction
      | some edge =>
        rw [hfind] at hnext
        obtain ⟨k', hm⟩ := mem_of_list_lookup hfind
        have heOk := hok.1 (k', edge) hm
        cases hct : cont.target with
        | «local» contB =>
          rw [hct] at hok
          obtain ⟨tgt, args⟩ := edge
          cases tgt with
          | «local» k =>
            simp only [Edge.eval, Cont.eval, hct, Thread.transfer] at hnext
            cases hen : Thread.enter image f k _ m (.call f contB (cont.guard.map (v[·])) :: s) with
            | none => rw [hen] at hnext; contradiction
            | some t' =>
              rw [hen] at hnext; cases hnext
              exact world_enter hclosed heOk (show WorldFrames P (.call f contB _ :: s) from ⟨hok.2, hfr⟩) hen
          | fn g =>
            simp only [Edge.eval, Cont.eval, hct, Thread.transfer] at hnext
            cases hen : Thread.enterFn image g _ m (.call f contB (cont.guard.map (v[·])) :: s) with
            | none => rw [hen] at hnext; contradiction
            | some t' =>
              rw [hen] at hnext; cases hnext
              exact world_enterFn hclosed hEntry0 heOk (show WorldFrames P (.call f contB _ :: s) from ⟨hok.2, hfr⟩) hen
          | sys | trap => simp [Edge.eval, Cont.eval, hct, Thread.transfer] at hnext
          | dyn | sigreturn => simp [edgeInWorld] at heOk
        | _ => rw [hct] at hok; simp at hok
    | ret args tag =>
      simp only [Block.eval, Terminator.eval, Thread.transfer] at hnext
      cases s with
      | nil => simp [Thread.ret] at hnext
      | cons fr rest =>
        cases fr with
        | call cf cb expected =>
          rw [Thread.ret_call] at hnext
          split at hnext
          · cases hen : Thread.enter image cf cb _ m rest with
            | none => rw [hen] at hnext; contradiction
            | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hfr.1 hfr.2 hen
          · contradiction
        | restorer | signal _ => exact False.elim hfr

private theorem bodyInWorld_advance {P : Sym → Nat → Bool} {f : Sym}
    {code : UserProcess.CodeMap} {count : Nat} {c} :
    ∀ {n : Nat} {body : Body KernelData n} {scope : Values Value n} {m : KernelData},
      bodyInWorld P f body = true →
      body.advance (dialect code) count scope m = some c →
      bodyInWorld P f c.body = true := by
  induction count with
  | zero => intro _ _ _ _ hok hadv; cases hadv; exact hok
  | succ count ih =>
    intro _ body scope m hok hadv
    cases body with
    | terminate => cases hadv; exact hok
    | letOp op args tail =>
      simp only [Block.advance, dialect_eval] at hadv
      split at hadv
      · exact ih (body := tail) hok hadv
      · cases hadv

private theorem world_step {P : Sym → Nat → Bool} {t u : Thread KernelData}
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    (hok : WorldOk P t) (hstep : t.step image = .next u) :
    WorldOk P u := by
  unfold Thread.step at hstep
  cases hf : image.func t.fn with
  | none => rw [hf] at hstep; contradiction
  | some F =>
    rw [hf] at hstep; dsimp only at hstep
    split at hstep
    · cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none => rw [hadv] at hstep; cases hstep
      | some c =>
        rw [hadv] at hstep; cases hstep
        exact ⟨hok.1, hok.2.1, bodyInWorld_advance hok.2.2 hadv⟩
    · exact world_transfer hclosed hEntry0 hok.2.1 hok.2.2 hstep

private theorem nonHeapSteps_of_stepsN_world {P : Sym → Nat → Bool}
    (hnoHeap : ∀ f b, P f b = true → f ≠ "malloc" ∧ f ≠ "free")
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    {n : Nat} {t u : Thread KernelData}
    (walk : StepsN image n t u) (hok : WorldOk P t) :
    NonHeapSteps n t u ∧ WorldOk P u := by
  induction walk with
  | zero t => exact ⟨.zero t, hok⟩
  | succ st rest ih =>
    have hok' := world_step hclosed hEntry0 hok st
    obtain ⟨nhs, hoku⟩ := ih hok'
    exact ⟨.succ (hnoHeap _ _ hok.1) st nhs, hoku⟩

private theorem nonHeapSteps_of_execWithin_world {P : Sym → Nat → Bool}
    (hnoHeap : ∀ f b, P f b = true → f ≠ "malloc" ∧ f ≠ "free")
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    {n : Nat} {t : Thread KernelData} {o : CFG.Output Value KernelData Reg.count}
    (ex : ExecWithin image n t o) (hok : WorldOk P t) :
    ∃ k u, NonHeapSteps k t u ∧ ReturnThread image [] o u ∧ WorldOk P u := by
  obtain ⟨k, u, _, walk, hdone⟩ := ex
  obtain ⟨nhs, hoku⟩ := nonHeapSteps_of_stepsN_world hnoHeap hclosed hEntry0 walk hok
  exact ⟨k, u, nhs, returnThread_of_done hdone, hoku⟩

private def calleeWorld (f : Sym) (_ : Nat) : Bool :=
  match f with
  | "__aio_close" | "__errno_location" | "__lock" | "__lockfile" | "__lseek"
  | "__ofl_lock" | "__ofl_unlock" | "__stdio_close" | "__stdio_seek"
  | "__stdio_write" | "__stdout_write" | "__syscall_ret" | "__unlist_locked_file"
  | "__unlock" | "__unlockfile" | "fflush" | "memcpy" | "sn_write" => true
  | _ => false

private theorem worldBlockCount_check (P : Sym → Nat → Bool) (f : Sym)
    {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, Certificates.FileReader.Closure.fileCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (Certificates.FileReader.Closure.fileCount f),
      !P f i.val || (e₀.func.blocks i.val).all (bodyInWorld P f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, P f b = true → e.func.blocks b = some body → bodyInWorld P f body = true := by
  intro e found b body hp hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < Certificates.FileReader.Closure.fileCount f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  have hc := checked ⟨b, hlt⟩
  simp only [hp, Bool.not_true, Bool.false_or, hb, Option.all_some] at hc
  exact hc

private theorem calleeWorld_noHeap (f : Sym) (b : Nat) (h : calleeWorld f b = true) :
    f ≠ "malloc" ∧ f ≠ "free" := by
  unfold calleeWorld at h; split at h <;> simp_all

local macro "entry0_sym" he:ident sym:str fn:ident place:ident : tactic => `(tactic|
  (have lookup : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   cases Option.some.inj (($he).symm.trans lookup); rfl))

private theorem calleeWorld_entry0 {g e} (hp : calleeWorld g 0 = true) (he : image.entry g = some e) :
    e.func.entry = 0 := by
  unfold calleeWorld at hp; split at hp
  · entry0_sym he "__aio_close" Fn.__aio_close.fn place___aio_close
  · entry0_sym he "__errno_location" Fn.__errno_location.fn place___errno_location
  · entry0_sym he "__lock" Fn.__lock.fn place___lock
  · entry0_sym he "__lockfile" Fn.__lockfile.fn place___lockfile
  · entry0_sym he "__lseek" Fn.__lseek.fn place___lseek
  · entry0_sym he "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock
  · entry0_sym he "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock
  · entry0_sym he "__stdio_close" Fn.__stdio_close.fn place___stdio_close
  · entry0_sym he "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek
  · entry0_sym he "__stdio_write" Fn.__stdio_write.fn place___stdio_write
  · entry0_sym he "__stdout_write" Fn.__stdout_write.fn place___stdout_write
  · entry0_sym he "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret
  · entry0_sym he "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file
  · entry0_sym he "__unlock" Fn.__unlock.fn place___unlock
  · entry0_sym he "__unlockfile" Fn.__unlockfile.fn place___unlockfile
  · entry0_sym he "fflush" Fn.fflush.fn place_fflush
  · entry0_sym he "memcpy" Fn.memcpy.fn place_memcpy
  · entry0_sym he "sn_write" Fn.sn_write.fn place_sn_write
  · contradiction

local macro "check_callee_sym" he:ident b:ident body:ident hb:ident sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact worldBlockCount_check calleeWorld $sym (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place) (by decide +kernel) $he $b $body rfl $hb)

private theorem calleeWorld_closed :
    ∀ {f e b body}, calleeWorld f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld calleeWorld f body = true := by
  intro f e b body hp he hb
  unfold calleeWorld at hp; split at hp
  · check_callee_sym he b body hb "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
  · check_callee_sym he b body hb "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_callee_sym he b body hb "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
  · check_callee_sym he b body hb "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_callee_sym he b body hb "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past
  · check_callee_sym he b body hb "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past
  · check_callee_sym he b body hb "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past
  · check_callee_sym he b body hb "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
  · check_callee_sym he b body hb "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past
  · check_callee_sym he b body hb "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_callee_sym he b body hb "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_callee_sym he b body hb "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_callee_sym he b body hb "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past
  · check_callee_sym he b body hb "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
  · check_callee_sym he b body hb "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_callee_sym he b body hb "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past
  · check_callee_sym he b body hb "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_callee_sym he b body hb "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past
  · contradiction

/-! ## 2. Non-heap `fclose` segments -/

private theorem closeArgsId : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.__stdio_close.live 2)) 55)[j] = j := by
  decide +kernel

private theorem closeBlock2Step (w : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    (Close.block 2 Fn.__stdio_close.b2 w m s).step image = .kernel w m (.block "__stdio_close" 2 3 s) := by
  apply KernelStep.instruction Close.syscallSite
  rw [Thread.blockStep_enter Close.lookup, Fn.__stdio_close.b2_eval, Thread.transfer_call_sys]
  congr 1
  change w.select (RegMap.args (entryMap (Fn.__stdio_close.live 2)) 55) = w
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => w[j]) (closeArgsId ⟨i, hi⟩)

private theorem runHookNonHeap (i : Fclose.Hook) (hc : calleeWorld i.target 0 = true)
    {c v m} {S : FnSpec KernelData} (ctx : Call → S.Ctx) {N : Nat}
    (body : SatisfiesWithin image i.target S (fun _ => N))
    (r : Fclose.Live c v) (wr : Writable code m (Fclose.childSlot c) 8)
    (read : i = .getln → Readable m (Fclose.fp c + 168) 8)
    (pre : ∀ inner, Fclose.HookArgs i c m v inner → S.pre (ctx inner) inner.args inner.mem)
    (abi : ∀ inner o, S.post (ctx inner) o → inner.Returns o) :
    ∃ inner o k, Fclose.HookArgs i c m v inner ∧ S.post (ctx inner) o ∧
      NonHeapSteps k (Fclose.block i.source i.body v m [])
        (Fclose.block (i.source + 1) i.resumeBody o.values o.store []) ∧
      Fclose.Live c o.values ∧ Llama2c.word o.values 5 = Llama2c.word v 5 := by
  obtain ⟨inner, call, args⟩ := Fclose.dispatch i r wr read []
  obtain ⟨tCallee, o, entCallee, execCallee, post⟩ := body (ctx inner) inner.args inner.mem (pre inner args)
  let fr := [Fclose.frame (i.source + 1) i.pc]
  have entFr : Thread.enterFn image i.target inner.args inner.mem fr =
      some (tCallee.withStack (tCallee.stack ++ fr)) := by
    rw [Thread.enterFn_stack (stack := []) fr, entCallee, Thread.enterFn_stack_eq entCallee]; rfl
  rw [entFr] at call
  obtain ⟨kCall, _, nhsCall⟩ := nonHeapSteps_of_blockStep
    (show "fclose" ≠ "malloc" ∧ "fclose" ≠ "free" by decide) Fclose.lookup call
  have hokC : WorldOk calleeWorld tCallee :=
    world_enterFn calleeWorld_closed calleeWorld_entry0 (s := []) hc trivial entCallee
  obtain ⟨kBody, uEnd, nhsBody, retEnd, huEnd⟩ :=
    nonHeapSteps_of_execWithin_world calleeWorld_noHeap calleeWorld_closed calleeWorld_entry0 execCallee hokC
  have ret := abi inner o post
  have hretStep : (uEnd.withStack (uEnd.stack ++ fr)).step image =
      .next (Fclose.block (i.source + 1) i.resumeBody o.values o.store []) := by
    obtain ⟨F, hF, hlast, hstk, hfin⟩ := retEnd
    have hret' : ReturnThread image fr o (uEnd.withStack (uEnd.stack ++ fr)) :=
      ⟨F, hF, hlast, by simp [hstk], hfin⟩
    rw [hret'.step]
    have acc : Frame.accepts (some ⟨64, i.pc⟩) o.tag = true := by
      rw [ret.1, args.guard wr]; cases i <;> rfl
    rw [Thread.ret_call_of_accepts acc, i.enter]; rfl
  have nhsAll := (nhsCall.trans (nhsBody.append fr)).trans
    (.succ (by change uEnd.fn ≠ "malloc" ∧ uEnd.fn ≠ "free"; exact calleeWorld_noHeap _ _ huEnd.1) hretStep (.zero _))
  exact ⟨inner, o, _, args, post, nhsAll, args.back r ret⟩

private theorem fcloseStartNonHeap {a : Fclose.Context} (hready : Fclose.Timer.Ready a) :
    ∃ t0 f cb w k,
      Thread.enterFn image "fclose" a.caller.args a.caller.mem [] = some t0 ∧
      NonHeapSteps k t0 (Close.block 2 Fn.__stdio_close.b2 w (Close.saved cb) [Fclose.frame 3 Fclose.closePC]) ∧
      Fclose.Child a.caller f (Fclose.pushed a.caller) Fclose.flushPC ∧
      Fclose.Child a.caller cb (Fflush.emptyStore f) Fclose.closePC ∧
      Llama2c.word cb.args 5 = 0 ∧ cb.args[22] = a.caller.args[22] ∧
      callNumber w = 3 ∧ (callArguments w).arg1 = (a.cb cb).fd.signExtend 64 ∧
      Llama2c.word w 4 = cb.rsp - 8 ∧ CalleeSavedKept cb.args w ∧ w[22] = cb.args[22] := by
  obtain ⟨t0, v1, ent0, ⟨k0, hk0, walk0⟩, live1, di1⟩ := Fclose.enter hready.start.entry []
  have h0Fn : t0 = Fclose.block 0 Fn.fclose.b0 a.caller.args a.caller.mem [] := by
    rw [Thread.enterFn_of_func Fclose.lookup] at ent0; exact (Option.some.inj ent0).symm
  have nhs0 : NonHeapSteps k0 t0 (Fclose.block 1 Fn.fclose.b1 v1 (Fclose.pushed a.caller) []) := by
    rw [h0Fn] at walk0 ⊢
    exact nonHeapSteps_of_singleBlock (F := Fn.fclose.ir place_fclose)
      fcloseBlockSafe Fclose.lookup walk0 (by change k0 ≤ 7; omega)
  obtain ⟨f, tFl, entFl, ⟨k1, hk1, walk1⟩, childFl⟩ := Fclose.flush hready.start.entry live1 di1 []
  have nhs1 : NonHeapSteps k1 (Fclose.block 1 Fn.fclose.b1 v1 (Fclose.pushed a.caller) []) tFl :=
    nonHeapSteps_of_singleBlock (F := Fn.fclose.ir place_fclose)
      fcloseBlockSafe Fclose.lookup walk1 (by change k1 ≤ 1; omega)
  have preFl : Fflush.emptySpec.pre f f.args f.mem := ⟨⟨rfl, rfl⟩, hready.start.flush f childFl⟩
  obtain ⟨tFlBare, oFl, entFlBare, execFl, postFl⟩ := Fflush.emptyWithin f f.args f.mem preFl
  let frFl := [Fclose.frame 2 Fclose.flushPC]
  have hFlEq : tFl = tFlBare.withStack (tFlBare.stack ++ frFl) := by
    have h1 : Thread.enterFn image "fflush" f.args f.mem frFl =
        some (tFlBare.withStack (tFlBare.stack ++ frFl)) := by
      rw [Thread.enterFn_stack (stack := []) frFl, entFlBare, Thread.enterFn_stack_eq entFlBare]; rfl
    exact Option.some.inj (entFl.symm.trans h1)
  have hokFl : WorldOk calleeWorld tFlBare :=
    world_enterFn calleeWorld_closed calleeWorld_entry0 (s := []) rfl trivial entFlBare
  obtain ⟨kFl, uFl, nhsFl, retFl, huFl⟩ :=
    nonHeapSteps_of_execWithin_world calleeWorld_noHeap calleeWorld_closed calleeWorld_entry0 execFl hokFl
  have pcFl := childFl.guard ((Fflush.pushFrame a.caller).writable (hready.start.entry.room.write 4 (by decide)))
  have hretFl : (uFl.withStack (uFl.stack ++ frFl)).step image =
      .next (Fclose.block 2 Fn.fclose.b2 oFl.values oFl.store []) := by
    obtain ⟨F, hF, hlast, hstk, hfin⟩ := retFl
    have hret' : ReturnThread image frFl oFl (uFl.withStack (uFl.stack ++ frFl)) :=
      ⟨F, hF, hlast, by simp [hstk], hfin⟩
    rw [hret'.step]
    have acc : Frame.accepts (some ⟨64, Fclose.flushPC⟩) oFl.tag = true := by
      rw [postFl.1.1, pcFl]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]; rfl
  obtain ⟨access, cbFn, wrFl⟩ := hready.start.callback f childFl
  have storeFl : oFl.store = Fflush.emptyStore f := postFl.2.2.1
  rw [storeFl] at hretFl
  obtain ⟨cb, tCl, entCl, ⟨k2, hk2, walk2⟩, childCl, bpCl⟩ :=
    Fclose.close (childFl.live postFl.1) access cbFn wrFl []
  have nhs2 : NonHeapSteps k2 (Fclose.block 2 Fn.fclose.b2 oFl.values (Fflush.emptyStore f) []) tCl :=
    nonHeapSteps_of_singleBlock (F := Fn.fclose.ir place_fclose)
      fcloseBlockSafe Fclose.lookup walk2 (by change k2 ≤ 3; omega)
  have readyCl := hready.close f cb childFl childCl
  obtain ⟨tClBare, w, regs, entClBare, ⟨kCl, _, walkCl⟩, sysCl, nrCl, argCl, _, spCl, abiCl, dfReqCl⟩ :=
    Close.requestAt cb [] (a.cb cb).fd readyCl.read readyCl.descriptor readyCl.allowed readyCl.rd readyCl.wr
  let frCl := [Fclose.frame 3 Fclose.closePC]
  have hClEq : tCl = tClBare.withStack (tClBare.stack ++ frCl) := by
    have h1 : Thread.enterFn image "__stdio_close" cb.args cb.mem frCl =
        some (tClBare.withStack (tClBare.stack ++ frCl)) := by
      rw [Thread.enterFn_stack (stack := []) frCl, entClBare, Thread.enterFn_stack_eq entClBare]; rfl
    exact Option.some.inj (entCl.symm.trans h1)
  have hokCl : WorldOk calleeWorld tClBare :=
    world_enterFn calleeWorld_closed calleeWorld_entry0 (s := []) rfl trivial entClBare
  obtain ⟨nhsCl, _⟩ := nonHeapSteps_of_stepsN_world calleeWorld_noHeap calleeWorld_closed calleeWorld_entry0 walkCl hokCl
  have hwrEq : w = regs := by
    have hstep := closeBlock2Step w (Close.saved cb) []
    have hb2 := KernelStep.instruction Close.syscallSite sysCl
    rw [hstep] at hb2; cases hb2; rfl
  subst hwrEq
  have hflStep : NonHeapSteps 1 (uFl.withStack (uFl.stack ++ frFl))
      (Fclose.block 2 Fn.fclose.b2 oFl.values (Fflush.emptyStore f) []) :=
    .succ (by change uFl.fn ≠ "malloc" ∧ uFl.fn ≠ "free"; exact calleeWorld_noHeap _ _ huFl.1) hretFl (.zero _)
  have nhsToCl : NonHeapSteps _ t0 tCl :=
    (((nhs0.trans nhs1).trans (hFlEq ▸ nhsFl.append frFl)).trans hflStep).trans nhs2
  have dfCb : cb.args[22] = a.caller.args[22] :=
    Musl.Stdio.Direction.enterFnDF entCl
      (Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, nhsToCl.toStepsN⟩
        (Musl.Stdio.Direction.startFn (s := []) (by decide) trivial ent0))
  have nhsAll := nhsToCl.trans (hClEq ▸ nhsCl.append frCl)
  have bp0 : Llama2c.word cb.args 5 = 0 := by rw [bpCl, postFl.2.1]; rfl
  exact ⟨t0, f, cb, w, _, ent0, nhsAll, childFl, childCl, bp0, dfCb, nrCl, argCl, spCl, abiCl, dfReqCl⟩

private theorem nonpermanentNonHeap {c v m kind} (r : Fclose.Live c v) (rep : FileRep m (Fclose.fp c) kind)
    (file : kind = .checkpoint ∨ kind = .tokenizer) (ax : Llama2c.word v 0 = 0) :
    ∃ w k, NonHeapSteps k (Fclose.block 3 Fn.fclose.b3 v m []) (Fclose.block 12 Fn.fclose.b12 w m []) ∧
      Fclose.Live c w ∧ Llama2c.word w 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 := by
  have comb : ∃ u, (Fclose.block 3 Fn.fclose.b3 v m []).blockStep image =
      .next (Fclose.block 4 Fn.fclose.b4 u m []) ∧
      Fclose.Live c u ∧ Llama2c.word u 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b3_eval]; unfold Llama2c.word at ax; rw [ax]
    refine ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, ?_⟩
    simp [Llama2c.word]
  obtain ⟨u, go3, r', bp3⟩ := comb
  have rd : Readable m (Fclose.fp c) 1 := rep.readable.sub (Nat.le_refl _) (by unfold Musl.Stdio.fileBytes; omega)
  have flag : ((memLoad m (Fclose.fp c) 8) &&& 1) = 0 := by
    have flags : memLoad m (Fclose.fp c) 32 &&& ~~~48 = 8 := by
      rcases file with rfl | rfl <;> simpa [field, FileKind.baseFlags] using rep.flags
    have bit := congrArg (fun f : BitVec 32 => f.getLsbD 0) flags
    rw [BitVec.getLsbD_and] at bit
    change (BitVec.getLsbD (memLoad m (Fclose.fp c) 32) 0 && true) = false at bit
    simp only [Bool.and_true] at bit
    have low : (memLoad m (Fclose.fp c) 32).extractLsb' 0 8 = memLoad m (Fclose.fp c) 8 := by
      simpa using LinuxUserProofs.VM.extractLsb'_memLoad m (Fclose.fp c) (n := 32) 0 8 (by decide) (by decide) (by decide)
    have bit' : (memLoad m (Fclose.fp c) 32)[0] = false := by simpa using bit
    rw [← low]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match i with
    | 0 => simp [bit']
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
    | _ + 8 => omega
  have next : ∃ w, (Fclose.block 4 Fn.fclose.b4 u m []).blockStep image =
      .next (Fclose.block 12 Fn.fclose.b12 w m []) ∧ Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word u 5 := by
    have bx : Value.get 64 u[3] = Fclose.fp c := r'.bx
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b4_eval, bx, ite_eq_left rd, flag]
    exact ⟨_, rfl, ⟨⟨r'.sp, r'.r13, r'.r14, r'.r15, r'.ctrl⟩, r'.bx⟩, rfl⟩
  obtain ⟨w, go4, reg4, bp4⟩ := next
  obtain ⟨k3, _, nhs3⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go3
  obtain ⟨k4, _, nhs4⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go4
  exact ⟨w, k3 + k4, nhs3.trans nhs4, reg4, bp4.trans bp3⟩

private theorem unlinkNonHeap {c m p n head v} (h : Fclose.LinkRoom c m p n head)
    (r : Fclose.Live c v) (ax : Llama2c.word v 0 = ListAdd.head) :
    ∃ w k, NonHeapSteps k (Fclose.block 14 Fn.fclose.b14 v m [])
      (Fclose.block 19 Fn.fclose.b19 w (Fclose.unlinked c m p n head) []) ∧
      Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
  let m' := Fclose.neighbor m p 112 n
  let kM := Fclose.neighbor m' n 104 p
  have first := Fclose.neighborFrame m p 112 n
  have both := first.trans (Fclose.neighborFrame m' n 104 p)
  have rdP : Readable m (Fclose.fp c + 104) 8 := h.access.readAt 104 8 (by decide) (by decide)
  have rdN : Readable m (Fclose.fp c + 112) 8 := h.access.readAt 112 8 (by decide) (by decide)
  have keep (off : Nat) (ho : off + 8 ≤ 232) (w : Range)
      (hw : w ∈ Fclose.neighborRange p 112 ++ Fclose.neighborRange n 104) :
      Apart m (Fclose.fp c + BitVec.ofNat 64 off) 8 w.1 w.2 :=
    (h.access.apartFrame (h.apart w hw).2.symm off 8 ho (by decide)).symm
  have atFirst (off : Nat) (ho : off + 8 ≤ 232) :
      field m' (Fclose.fp c) off 64 = field m (Fclose.fp c) off 64 :=
    first.load (h.access.readAt off 8 ho (by decide)).1 (fun w hw => keep off ho w (List.mem_append_left _ hw))
  have atBoth (off : Nat) (ho : off + 8 ≤ 232) : field kM (Fclose.fp c) off 64 = field m (Fclose.fp c) off 64 :=
    both.load (h.access.readAt off 8 ho (by decide)).1 (keep off ho)
  have hprev : memLoad m (Fclose.fp c + 104) 64 = p := h.previous
  have hnext : memLoad m (Fclose.fp c + 112) 64 = n := h.next
  -- b14 → (b15) → b16
  have step14 : ∃ u k1, NonHeapSteps k1 (Fclose.block 14 Fn.fclose.b14 v m [])
      (Fclose.block 16 Fn.fclose.b16 u m' []) ∧ Fclose.Live c u ∧ Llama2c.word u 0 = Llama2c.word v 0 ∧ Llama2c.word u 5 = Llama2c.word v 5 := by
    have bx : Value.get 64 v[3] = Fclose.fp c := r.bx
    by_cases hp : p = 0
    · have hm' : m' = m := by simp [m', Fclose.neighbor, hp]
      rw [hm']
      have go : ∃ u, (Fclose.block 14 Fn.fclose.b14 v m []).blockStep image = .next (Fclose.block 16 Fn.fclose.b16 u m []) ∧
          Fclose.Live c u ∧ Llama2c.word u 0 = Llama2c.word v 0 ∧ Llama2c.word u 5 = Llama2c.word v 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b14_eval, bx, ite_eq_left rdP, hprev, hp]
        exact ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, rfl, rfl⟩
      obtain ⟨u, go, rest⟩ := go
      obtain ⟨k1, _, nhs1⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go
      exact ⟨u, k1, nhs1, rest⟩
    · have hm' : m' = memStore m (p + 112) n := by unfold m' Fclose.neighbor; rw [ite_eq_right hp]
      rw [hm']
      have go1 : ∃ u1, (Fclose.block 14 Fn.fclose.b14 v m []).blockStep image = .next (Fclose.block 15 Fn.fclose.b15 u1 m []) ∧
          Fclose.Live c u1 ∧ Llama2c.word u1 0 = Llama2c.word v 0 ∧ Llama2c.word u1 5 = Llama2c.word v 5 ∧ Llama2c.word u1 2 = p := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b14_eval, bx, ite_eq_left rdP, hprev]
        simp only [BitVec.and_self, Refine.testFlags_ZF, beq_iff_eq, hp, ↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, rfl, rfl, rfl⟩
      obtain ⟨u1, go1, reg1, ax1, bp1, dx1⟩ := go1
      have go2 : ∃ u2, (Fclose.block 15 Fn.fclose.b15 u1 m []).blockStep image =
          .next (Fclose.block 16 Fn.fclose.b16 u2 (memStore m (p + 112) n) []) ∧
          Fclose.Live c u2 ∧ Llama2c.word u2 0 = Llama2c.word v 0 ∧ Llama2c.word u2 5 = Llama2c.word v 5 := by
        have bx' : Value.get 64 u1[3] = Fclose.fp c := reg1.bx
        unfold Llama2c.word at dx1
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b15_eval, bx', dx1, ite_eq_left rdN, hnext, image_code, ite_eq_left (h.pWrite hp)]
        exact ⟨_, rfl, ⟨⟨reg1.sp, reg1.r13, reg1.r14, reg1.r15, reg1.ctrl⟩, reg1.bx⟩, ax1, bp1⟩
      obtain ⟨u2, go2, rest⟩ := go2
      obtain ⟨k1a, _, nhs1a⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go1
      obtain ⟨k1b, _, nhs1b⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go2
      exact ⟨u2, _, nhs1a.trans nhs1b, rest⟩
  obtain ⟨u, k1, nhs1, ru, axu, bpu⟩ := step14
  -- b16 → (b17) → b18
  have step16 : ∃ w k2, NonHeapSteps k2 (Fclose.block 16 Fn.fclose.b16 u m' [])
      (Fclose.block 18 Fn.fclose.b18 w kM []) ∧ Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word u 0 ∧ Llama2c.word w 5 = Llama2c.word u 5 := by
    have bx : Value.get 64 u[3] = Fclose.fp c := ru.bx
    have rdN' : Readable m' (Fclose.fp c + 112) 8 := first.readable rdN
    have next' : memLoad m' (Fclose.fp c + 112) 64 = n := (atFirst 112 (by decide)).trans h.next
    by_cases hn : n = 0
    · have hkM : kM = m' := by simp [kM, Fclose.neighbor, hn]
      rw [hkM]
      have go : ∃ w, (Fclose.block 16 Fn.fclose.b16 u m' []).blockStep image = .next (Fclose.block 18 Fn.fclose.b18 w m' []) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word u 0 ∧ Llama2c.word w 5 = Llama2c.word u 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b16_eval, bx, ite_eq_left rdN', next', hn]
        exact ⟨_, rfl, ⟨⟨ru.sp, ru.r13, ru.r14, ru.r15, ru.ctrl⟩, ru.bx⟩, rfl, rfl⟩
      obtain ⟨w, go, rest⟩ := go
      obtain ⟨k2, _, nhs2⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go
      exact ⟨w, k2, nhs2, rest⟩
    · have hkM : kM = memStore m' (n + 104) p := by unfold kM Fclose.neighbor; rw [ite_eq_right hn]
      rw [hkM]
      have go1 : ∃ w1, (Fclose.block 16 Fn.fclose.b16 u m' []).blockStep image = .next (Fclose.block 17 Fn.fclose.b17 w1 m' []) ∧
          Fclose.Live c w1 ∧ Llama2c.word w1 0 = Llama2c.word u 0 ∧ Llama2c.word w1 5 = Llama2c.word u 5 ∧ Llama2c.word w1 2 = n := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b16_eval, bx, ite_eq_left rdN', next']
        simp only [BitVec.and_self, Refine.testFlags_ZF, beq_iff_eq, hn, ↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨ru.sp, ru.r13, ru.r14, ru.r15, ru.ctrl⟩, ru.bx⟩, rfl, rfl, rfl⟩
      obtain ⟨w1, go1, reg1, ax1, bp1, dx1⟩ := go1
      have go2 : ∃ w2, (Fclose.block 17 Fn.fclose.b17 w1 m' []).blockStep image =
          .next (Fclose.block 18 Fn.fclose.b18 w2 (memStore m' (n + 104) p) []) ∧
          Fclose.Live c w2 ∧ Llama2c.word w2 0 = Llama2c.word u 0 ∧ Llama2c.word w2 5 = Llama2c.word u 5 := by
        have bx' : Value.get 64 w1[3] = Fclose.fp c := reg1.bx
        unfold Llama2c.word at dx1
        have rdP' : Readable m' (Fclose.fp c + 104) 8 := first.readable rdP
        have prev' : memLoad m' (Fclose.fp c + 104) 64 = p := (atFirst 104 (by decide)).trans h.previous
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b17_eval, bx', dx1,
          ite_eq_left rdP', prev',
          image_code, ite_eq_left (first.writable (h.nWrite hn))]
        exact ⟨_, rfl, ⟨⟨reg1.sp, reg1.r13, reg1.r14, reg1.r15, reg1.ctrl⟩, reg1.bx⟩, ax1, bp1⟩
      obtain ⟨w2, go2, rest⟩ := go2
      obtain ⟨k2a, _, nhs2a⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go1
      obtain ⟨k2b, _, nhs2b⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go2
      exact ⟨w2, _, nhs2a.trans nhs2b, rest⟩
  obtain ⟨w, k2, nhs2, rw_, axw, bpw⟩ := step16
  -- b18 → (b23) → b19
  have valHd : memLoad kM ListAdd.head 64 = head := (both.load h.list.1.1 (fun x hx => (h.apart x hx).1)).trans h.list.2.2
  have axW : Value.get 64 w[0] = ListAdd.head := axw.trans (axu.trans ax)
  have bxW : Value.get 64 w[3] = Fclose.fp c := rw_.bx
  have step18 : ∃ z k3, NonHeapSteps k3 (Fclose.block 18 Fn.fclose.b18 w kM [])
      (Fclose.block 19 Fn.fclose.b19 z (Fclose.unlinked c m p n head) []) ∧
      Fclose.Live c z ∧ Llama2c.word z 5 = Llama2c.word w 5 := by
    unfold Fclose.unlinked; dsimp only
    change ∃ z k3, NonHeapSteps k3 (Fclose.block 18 Fn.fclose.b18 w kM [])
      (Fclose.block 19 Fn.fclose.b19 z (if head = Fclose.fp c then memStore kM ListAdd.head n else kM) []) ∧ _
    by_cases hhd : head = Fclose.fp c
    · rw [ite_eq_left hhd]
      have go1 : ∃ z1, (Fclose.block 18 Fn.fclose.b18 w kM []).blockStep image = .next (Fclose.block 23 Fn.fclose.b23 z1 kM []) ∧
          Fclose.Live c z1 ∧ Value.get 64 z1[0] = ListAdd.head ∧ Llama2c.word z1 5 = Llama2c.word w 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b18_eval, axW, bxW, ite_eq_left (both.readable h.list.1), valHd, hhd]
        simp only [cmpSpec_ZF, beq_self_eq_true, ↓reduceIte, Thread.transfer_jump_local,
          Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨rw_.sp, rw_.r13, rw_.r14, rw_.r15, rw_.ctrl⟩, rw_.bx⟩, axW, rfl⟩
      obtain ⟨z1, go1, reg1, ax1, bp1⟩ := go1
      have go2 : ∃ z2, (Fclose.block 23 Fn.fclose.b23 z1 kM []).blockStep image =
          .next (Fclose.block 19 Fn.fclose.b19 z2 (memStore kM ListAdd.head n) []) ∧
          Fclose.Live c z2 ∧ Llama2c.word z2 5 = Llama2c.word w 5 := by
        have bx1 : Value.get 64 z1[3] = Fclose.fp c := reg1.bx
        have rdN'' : Readable kM (Fclose.fp c + 112) 8 := both.readable rdN
        have next'' : memLoad kM (Fclose.fp c + 112) 64 = n := (atBoth 112 (by decide)).trans h.next
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b23_eval, ax1, bx1,
          ite_eq_left rdN'', next'',
          image_code, ite_eq_left (both.writable h.list.2.1)]
        exact ⟨_, rfl, ⟨⟨reg1.sp, reg1.r13, reg1.r14, reg1.r15, reg1.ctrl⟩, reg1.bx⟩, bp1⟩
      obtain ⟨z2, go2, rest⟩ := go2
      obtain ⟨k3a, _, nhs3a⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go1
      obtain ⟨k3b, _, nhs3b⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go2
      exact ⟨z2, _, nhs3a.trans nhs3b, rest⟩
    · rw [ite_eq_right hhd]
      have go : ∃ z, (Fclose.block 18 Fn.fclose.b18 w kM []).blockStep image = .next (Fclose.block 19 Fn.fclose.b19 z kM []) ∧
          Fclose.Live c z ∧ Llama2c.word z 5 = Llama2c.word w 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b18_eval, axW, bxW, ite_eq_left (both.readable h.list.1), valHd]
        simp only [cmpSpec_ZF, beq_iff_eq, hhd, ↓reduceIte, Thread.transfer_jump_local,
          Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨rw_.sp, rw_.r13, rw_.r14, rw_.r15, rw_.ctrl⟩, rw_.bx⟩, rfl⟩
      obtain ⟨z, go, rest⟩ := go
      obtain ⟨k3, _, nhs3⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup go
      exact ⟨z, k3, nhs3, rest⟩
  obtain ⟨z, k3, nhs3, rz, bpz⟩ := step18
  exact ⟨z, _, (nhs1.trans nhs2).trans nhs3, rz, bpz.trans (bpw.trans bpu)⟩

private theorem fcloseToNullFreeNonHeap {c m v kind p n head}
    (r : Fclose.Live c v) (rep : FileRep m (Fclose.fp c) kind)
    (file : kind = .checkpoint ∨ kind = .tokenizer) (ax : Llama2c.word v 0 = 0)
    (h : Fclose.ReleaseRoom c m p n head) :
    ∃ innerNull w20 uNull k, 0 < k ∧
      Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc] = some uNull ∧
      NonHeapSteps k (Fclose.block 3 Fn.fclose.b3 v m []) uNull ∧
      Fclose.HookArgs .getln c (Fclose.unlocked c m p n head) w20 innerNull ∧
      Fclose.Live c w20 ∧ Llama2c.word w20 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 ∧
      Llama2c.word innerNull.args 7 = 0 ∧ innerNull.Returnable ∧ innerNull.ret = Fclose.Hook.getln.pc ∧
      innerNull.args[22] = v[22] := by
  obtain ⟨u12, kA, nhsA, r12, bp12⟩ := nonpermanentNonHeap r rep file ax
  -- unlist hook
  obtain ⟨iU, oU, kB, argsU, postU, nhsB, r13, bp13⟩ :=
    runHookNonHeap .unlist rfl (S := unlistSpec) id unlist_locked_file_within r12 h.unlist.write
      (fun e => nomatch e) (fun _ a => ⟨⟨rfl, rfl⟩, a.returnable h.unlist.read h.unlist.write⟩) (fun _ _ z => z.1)
  have mU : oU.store = Fclose.unlistStore c m := postU.2.trans argsU.store
  rw [mU] at nhsB
  -- lock hook
  have heldL := KeptBytes.store (Fclose.unlistStore c m) (Fclose.childSlot c) Fclose.Hook.lock.pc
  obtain ⟨iL, oL, kC, argsL, postL, nhsC, r14, bp14⟩ :=
    runHookNonHeap .lock rfl (S := OpenList.spec) id OpenList.within r13 h.lock.wr (fun e => nomatch e)
      (fun _ a => by
        refine ⟨⟨rfl, rfl⟩, a.returnable h.lock.rd h.lock.wr, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [id]; rw [a.sp, a.store]; exact heldL.readable h.lock.innerRd
        · dsimp only [id]; rw [a.sp, a.store]; exact heldL.writable h.lock.innerWr
        · dsimp only [id]; rw [a.sp, a.store]; exact Apart.of_space' heldL.space h.lock.separate
        · rw [a.store]; exact heldL.readable h.lock.flag.1
        · rw [a.store]; exact (memLoad_memStore_apart_kernel _ _ (by decide) h.lock.apart.1).trans h.lock.flag.2
        · dsimp only [id]; rw [a.sp, a.store]; exact Apart.of_space' heldL.space h.lock.apart.2)
      (fun _ _ z => z.1)
  have mL : oL.store = Fclose.locked c m := by
    have st : oL.store = OpenList.saved iL := postL.2.1
    rw [st, OpenList.saved, argsL.sp, argsL.store]; rfl
  rw [mL] at nhsC
  -- unlink
  obtain ⟨w19, kD, nhsD, r19, bp19⟩ := unlinkNonHeap h.links r14 postL.2.2
  -- unlock hook
  obtain ⟨rdLk, valLk, apLk⟩ := h.unlock.lock rfl
  obtain ⟨iK, oK, kE, argsK, postK, nhsE, r20, bp20⟩ :=
    runHookNonHeap .unlock rfl (S := ListLock.listUnlockSpec) id ListLock.list_unlock_within r19 h.unlock.write
      (fun e => nomatch e)
      (fun _ a => by
        refine ⟨⟨rfl, rfl⟩, a.returnable h.unlock.read h.unlock.write, ?_, ?_⟩
        · rw [a.store]; exact (KeptBytes.store _ _ Fclose.Hook.unlock.pc).readable rdLk
        · rw [a.store]; exact (memLoad_memStore_apart_kernel _ _ (by decide) apLk).trans valLk)
      (fun _ _ z => z.1)
  have mK : oK.store = Fclose.unlocked c m p n head := postK.2.trans argsK.store
  rw [mK] at nhsE
  -- dispatch .getln (b20 → free(NULL))
  obtain ⟨rdG, valG⟩ := h.buffer.getln rfl
  obtain ⟨innerNull, callG, argsG⟩ := Fclose.dispatch .getln r20 h.buffer.write (fun _ => rdG) []
  have entNull : ∃ uNull, Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc] = some uNull := by
    rw [Thread.enterFn_of_func freeLookup]; exact ⟨_, rfl⟩
  obtain ⟨uNull, entNull⟩ := entNull
  change (Fclose.block 20 Fn.fclose.b20 oK.values (Fclose.unlocked c m p n head) []).blockStep image =
    .ofOption (Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc]) at callG
  rw [entNull] at callG
  obtain ⟨kF, hkFpos, nhsF⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup callG
  have nhsAll := (((nhsA.trans nhsB).trans nhsC).trans nhsD).trans (nhsE.trans nhsF)
  have src3 : Thread.enter image "fclose" 3 v m [] = some (Fclose.block 3 Fn.fclose.b3 v m []) := by
    rw [Thread.enter_of_func Fclose.lookup]; rfl
  have dfNull : innerNull.args[22] = v[22] :=
    Musl.Stdio.Direction.enterFnDF entNull
      (Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, nhsAll.toStepsN⟩
        (show Musl.Stdio.Direction.Start v[22] (Fclose.block 3 Fn.fclose.b3 v m []) from
          ⟨_, _, _, _, [], by decide, trivial, rfl, src3⟩).running)
  exact ⟨innerNull, oK.values, uNull, _, by omega, entNull, nhsAll, argsG, r20,
    bp20.trans (bp19.trans (bp14.trans (bp13.trans bp12))),
    (argsG.arg _ rfl).trans valG, argsG.returnable h.buffer.read h.buffer.write,
    argsG.guard h.buffer.write, dfNull⟩

private theorem libcFreeLookup : image.func "__libc_free" = some (Fn.__libc_free.ir place___libc_free) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_free.fn, place___libc_free⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__libc_free")) rfl

private inductive InSymSteps (f : Sym) : Nat → Thread KernelData → Thread KernelData → Prop where
  | zero (t : Thread KernelData) (hfn : t.fn = f) : InSymSteps f 0 t t
  | succ {n : Nat} {t u v : Thread KernelData}
      (hfn : t.fn = f)
      (step : t.step image = .next u)
      (rest : InSymSteps f n u v) :
      InSymSteps f (n + 1) t v

private theorem InSymSteps.fn {f : Sym} {n : Nat} {t u : Thread KernelData}
    (h : InSymSteps f n t u) : t.fn = f := by
  cases h with
  | zero _ hfn => exact hfn
  | succ hfn _ _ => exact hfn

private theorem InSymSteps.trans {f : Sym} {n m : Nat} {t u v : Thread KernelData}
    (h1 : InSymSteps f n t u) (h2 : InSymSteps f m u v) : InSymSteps f (n + m) t v := by
  induction h1 with
  | zero _ _ => simpa using h2
  | succ hfn st _ ih => simpa [Nat.succ_add] using InSymSteps.succ hfn st (ih h2)

private theorem inSymSteps_of_singleBlock {f : Sym} {F : Func KernelData} {n : Nat} {t u : Thread KernelData}
    (hfn : t.fn = f) (hufn : u.fn = f) (hF : image.func t.fn = some F)
    (walk : StepsN image n t u) (hle : n ≤ max 1 ((F.counts t.label).length - t.index)) :
    InSymSteps f n t u := by
  induction walk with
  | zero t => exact .zero t hfn
  | @succ m t v w step rest ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hst := step
      rw [Thread.step_inside hF hlt] at hst
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none => rw [hadv] at hst; cases hst
      | some c =>
        rw [hadv] at hst; cases hst
        exact .succ hfn step (ih hfn hufn hF (by dsimp only; omega))
    · have hm0 : m = 0 := by omega
      subst hm0
      cases rest with
      | zero _ => exact .succ hfn step (.zero _ hufn)

private theorem inSymSteps_of_done_aux {f : Sym} {F : Func KernelData} {k : Nat} {t u : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count}
    (hfn : t.fn = f) (hF : image.func t.fn = some F)
    (walk : StepsN image k t u) (hle : k ≤ (F.counts t.label).length - t.index)
    (hb : t.blockStep image = .done o) :
    InSymSteps f k t u ∧ u.fn = f := by
  induction walk with
  | zero t => exact ⟨.zero t hfn, hfn⟩
  | @succ m t v w step rest ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hst := step
      rw [Thread.step_inside hF hlt] at hst
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none => rw [hadv] at hst; cases hst
      | some c =>
        rw [hadv] at hst; cases hst
        have hb' : ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep image = .done o :=
          (blockStep_of_advance hadv).trans hb
        obtain ⟨his, hufn⟩ := ih hfn hF (by dsimp only; omega) hb'
        exact ⟨.succ hfn step his, hufn⟩
    · have hlast : t.step image = .done o := by
        rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF, hb]
      rw [hlast] at step; cases step

private theorem inSymSteps_of_blockStep {f : Sym} {F : Func KernelData} {t u : Thread KernelData}
    (hfn : t.fn = f) (hufn : u.fn = f) (hF : image.func t.fn = some F) (hb : t.blockStep image = .next u) :
    ∃ k, 0 < k ∧ InSymSteps f k t u :=
  ⟨max 1 ((F.counts t.label).length - t.index), by omega,
    inSymSteps_of_singleBlock hfn hufn hF (StepsN.of_blockStep hF hb) (Nat.le_refl _)⟩

private theorem inSymSteps_of_blockStep_done {f : Sym} {F : Func KernelData}
    {o : CFG.Output Value KernelData Reg.count} {t : Thread KernelData}
    (hfn : t.fn = f) (_hstk : t.stack = []) (hF : image.func t.fn = some F) (hb : t.blockStep image = .done o) :
    ∃ k u, InSymSteps f k t u ∧ ReturnThread image [] o u ∧ u.fn = f := by
  obtain ⟨k, u, hk, walk, hu⟩ := stepsN_blockStep t hF
  have huDone : u.step image = .done o := hu.trans hb
  obtain ⟨his, hufn⟩ := inSymSteps_of_done_aux hfn hF walk hk hb
  exact ⟨k, u, his, returnThread_of_done huDone, hufn⟩

private theorem freeNullBodyNonHeap {c : Call} (ret : c.Returnable) (null : Llama2c.word c.args 7 = 0) :
    ∃ t0 t1 uEnd o k,
      Thread.enterFn image "free" c.args c.mem [] = some t0 ∧
      Thread.enterFn image "__libc_free" c.args c.mem [] = some t1 ∧
      t0.step image = .next t1 ∧
      InSymSteps "__libc_free" k t1 uEnd ∧ ReturnThread image [] o uEnd ∧
      uEnd.fn = "__libc_free" ∧ c.Returns o ∧ o.store = c.mem ∧ o.values[22] = c.args[22] := by
  let b0 : Thread KernelData := ⟨"__libc_free", 0, 0, ⟨c.args, Fn.__libc_free.b0 place___libc_free, c.mem⟩, []⟩
  let b38 (v : Regs) : Thread KernelData := ⟨"__libc_free", 38, 0, ⟨v, Fn.__libc_free.b38 place___libc_free, c.mem⟩, []⟩
  have ent1 : Thread.enterFn image "__libc_free" c.args c.mem [] = some b0 := by
    rw [Thread.enterFn_of_func libcFreeLookup]; rfl
  obtain ⟨t0, ent0, jump0⟩ := FileHeap.jump true c.args c.mem []
  have step0 : t0.step image = .next b0 := by
    obtain ⟨kJ, hkJ, h1⟩ := jump0 b0 ent1
    cases h1 with
    | zero =>
      change Thread.enterFn image "free" c.args c.mem [] = some b0 at ent0
      rw [Thread.enterFn_of_func freeLookup, Thread.enter_of_func freeLookup] at ent0
      cases hb : (Fn.free.ir place_free).blocks (Fn.free.ir place_free).entry with
      | none => rw [hb] at ent0; cases ent0
      | some body =>
        rw [hb] at ent0
        have hfn : "free" = "__libc_free" := congrArg Thread.fn (Option.some.inj ent0)
        exact absurd hfn (by decide)
    | succ st rest =>
      cases rest with
      | zero => exact st
      | succ _ _ => omega
  have br0 : ∃ v, b0.blockStep image = .next (b38 v) ∧ Llama2c.word v 4 = c.rsp ∧ CalleeSavedKept c.args v ∧ v[22] = c.args[22] := by
    unfold Llama2c.word at null
    rw [Thread.blockStep_enter libcFreeLookup, Fn.__libc_free.b0_eval, null]
    exact ⟨_, rfl, rfl, CalleeSavedKept.refl _, rfl⟩
  obtain ⟨v, hb0, sp, abi, df0⟩ := br0
  have fin38 : ∃ o, (b38 v).blockStep image = .done o ∧ c.Returns o ∧ o.store = c.mem ∧ o.values[22] = v[22] := by
    unfold Llama2c.word at sp
    rw [Thread.blockStep_enter libcFreeLookup, Fn.__libc_free.b38_eval, sp]
    have tag : memLoad c.mem c.rsp 64 = c.ret := rfl
    simp only [ret.1, tag, ret.2, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    exact ⟨_, rfl, ⟨rfl, rfl, abi⟩, rfl, rfl⟩
  obtain ⟨o, hb38, retO, stO, df1⟩ := fin38
  obtain ⟨k0, _, nhs0⟩ := inSymSteps_of_blockStep (f := "__libc_free") rfl rfl libcFreeLookup hb0
  obtain ⟨k1, uEnd, nhs1, retEnd, hfnEnd⟩ := inSymSteps_of_blockStep_done (f := "__libc_free") rfl rfl libcFreeLookup hb38
  exact ⟨t0, b0, uEnd, o, _, ent0, ent1, step0, nhs0.trans nhs1, retEnd, hfnEnd, retO, stO, df1.trans df0⟩

private theorem fcloseAfterFreeNonHeap {c m v} {a : Mallocng.HeapCall} {mid : Fclose.Out} {H' : HeapState}
    (h : Fclose.FreeRoom c a) (old : HeapInv a.E a.call.mem a.H)
    (args : Fclose.HookArgs .file c m v a.call) (r : Fclose.Live c v)
    (heap : HeapPost a mid H' Mallocng.freeScratch none) :
    ∃ o k uEnd, NonHeapSteps k (Fclose.block 22 Fn.fclose.b22 mid.values mid.store []) uEnd ∧
      ReturnThread image [] o uEnd ∧ uEnd.fn = "fclose" ∧
      c.Returns o ∧ Llama2c.word o.values 0 = ((Llama2c.word v 5).setWidth 32).setWidth 64 ∧
      o.store = mid.store ∧ o.values[3].width = 64 := by
  obtain ⟨reg, bp⟩ := args.back r heap.returns
  have br22 : ∃ w, (Fclose.block 22 Fn.fclose.b22 mid.values mid.store []).blockStep image =
      .next (Fclose.block 5 Fn.fclose.b5 w mid.store []) ∧ Fflush.Kept c w ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b22_eval]
    exact ⟨_, rfl, ⟨reg.sp, reg.r13, reg.r14, reg.r15, reg.ctrl⟩, bp⟩
  obtain ⟨w, hb22, live5, bp5⟩ := br22
  have ef := h.after old heap
  have a3 : Value.get 64 w[4] = StackWords.slot c (3 : Fflush.Slot) := live5.sp
  have a2 : Value.get 64 w[4] + 8 = StackWords.slot c (2 : Fflush.Slot) := by rw [a3]; unfold StackWords.slot; dsimp; bv_omega
  have a1 : Value.get 64 w[4] + 16 = StackWords.slot c (1 : Fflush.Slot) := by rw [a3]; unfold StackWords.slot; dsimp; bv_omega
  have a0 : Value.get 64 w[4] + 24 = StackWords.slot c (0 : Fflush.Slot) := by rw [a3]; unfold StackWords.slot; dsimp; bv_omega
  have retW : memLoad mid.store (StackWords.slot c (0 : Fflush.Slot)) 64 = c.ret := by
    simpa [StackWords.readSaved, Fflush.spills, StackWords.slot, Call.ret] using ef.saved 0 (by decide)
  have done5 : ∃ o, (Fclose.block 5 Fn.fclose.b5 w mid.store []).blockStep image = .done o ∧
      c.Returns o ∧ Llama2c.word o.values 0 = ((Llama2c.word w 5).setWidth 32).setWidth 64 ∧
      o.store = mid.store ∧ o.values[3].width = 64 := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b5_eval, a2, a1, a0]
    simp only [a3, ef.read 3 (by decide), ef.read 2 (by decide), ef.read 1 (by decide), ef.read 0 (by decide),
      retW, ef.low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ⟨rfl, ?_, ef.saved 3 (by decide), ef.saved 2 (by decide), ef.saved 1 (by decide),
      live5.r13, live5.r14, live5.r15, live5.ctrl⟩, rfl, rfl, rfl⟩
    change StackWords.slot c (3 : Fflush.Slot) + 32 = c.rsp + 8; unfold StackWords.slot; dsimp; bv_omega
  obtain ⟨o, hb5, retO, axO, stO, w3⟩ := done5
  obtain ⟨k22, _, nhs22⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup hb22
  obtain ⟨k5, uEnd, nhs5, retEnd, hfnEnd⟩ := nonHeapSteps_of_blockStep_done fcloseBlockSafe rfl Fclose.lookup hb5
  exact ⟨o, _, uEnd, nhs22.trans nhs5, retEnd, hfnEnd, retO, bp5 ▸ axO, stO, w3⟩

/-! ## 3. Shared `Shifted`, `NoEntry`, `TimersExpired`, and `free` helpers -/

private theorem timers_sameMem {a b : KernelData} (h : TimersExpired a b) : SameMem a b :=
  ⟨h.memory.1, h.memory.2.1, (expiredFileFrame h).1⟩

private theorem timers_append {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h2)

private theorem timers_memStore {a b : KernelData} (h : TimersExpired a b) (addr : Ptr) (val : Ptr) :
    TimersExpired (memStore a addr val) (memStore b addr val) :=
  h.mapKernel (fun k => memStore k addr val)
    (fun k => by obtain ⟨_, hk⟩ := (KeptBytes.store k addr val).eq; rw [hk])
    (fun _ _ _ _ tm => ⟨tm, memStore_expiredKernel ..⟩)

private theorem timers_setTask {a b : KernelData} {t : Tid} {task : Task}
    (h : TimersExpired a b) : TimersExpired (a.setTask t task) (b.setTask t task) :=
  h.mapKernel (fun k => k.setTask t task) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm, rfl⟩)

private theorem timersExpired_expiryKeeps (m₀ : KernelData) : ExpiryKeeps (TimersExpired m₀) :=
  fun _ _ _ _ _ tm found target armed h => h.appendExpiry tm found target armed

private theorem timersRest_currentProcess {a b : KernelData} (h : TimersExpired a b) :
    b.currentProcess? = a.currentProcess? := by
  have r := timers_rest h
  have hc : b.current = a.current := by simpa using congrArg KernelData.current r
  have ht : b.tasks = a.tasks := by simpa using congrArg KernelData.tasks r
  have hp : b.processes = a.processes := by simpa using congrArg KernelData.processes r
  unfold KernelData.currentProcess? KernelData.currentTask? KernelData.task? KernelData.process?
  rw [hc, ht, hp]

private theorem auxvOutside_sameMem {m m' : KernelData} {ws : List Range}
    (same : SameMem m m') (h : AuxvOutside ws m) : AuxvOutside ws m' := by
  obtain ⟨rd, aux, len, at_, rnd, apart⟩ := h
  have e := same.load libcAuxvAddr 64
  refine ⟨same.readable rd, aux, len, ?_, fun x hx h25 => same.readable (rnd x hx h25),
    fun w hw => by rw [e]; exact apart w hw⟩
  rw [e]
  obtain ⟨r1, r2, r3⟩ := at_
  exact ⟨same.readable r1,
    fun i hi => ⟨(r2 i hi).1, (r2 i hi).2.1, (r2 i hi).2.2.1,
      (same.load _ _).trans (r2 i hi).2.2.2.1, (same.load _ _).trans (r2 i hi).2.2.2.2⟩,
    (same.load _ _).trans r3⟩

private theorem heapPre_timers {c : HeapCall} {args : Regs} {m₀ m : KernelData}
    {depth : Nat} {req : Option Nat}
    (h : HeapPre c args m₀ depth req) (times : TimersExpired m₀ m) :
    HeapPre { c with call := { c.call with mem := m } } args m depth req := by
  have sm := timers_sameMem times
  have hproc := timersRest_currentProcess times
  refine ⟨⟨h.holds.1, rfl⟩, ?_, sm.injective h.inj, sm.heapInv h.inv, sm.errnoOk h.errno,
    h.fs, h.df, ⟨h.stack.1, sm.readable h.stack.2.1, sm.writable h.stack.2.2⟩,
    h.keepApartAtLeastOne, fun k hk => sm.readable (h.keepMappedAtLeastOne k hk),
    h.scratchApart, sm.heapSys h.sys (Musl.CallsReady.expiryKeeps.along times h.sys.ready) hproc,
    fun cold => auxvOutside_sameMem sm (h.auxv cold), h.rspAlign, h.tlsApart, h.code, ?_⟩
  · refine ⟨sm.readable (h.holds.2 ▸ h.ret.1), ?_⟩
    change (memLoad m c.call.rsp 64).toNat < Memory.userLimit
    rw [sm.load, h.holds.2]; exact h.ret.2
  · intro n hreq hsmall proc lim hcur hlim
    rw [hproc] at hcur
    exact h.room n hreq hsmall proc lim hcur hlim

private theorem kernelKept_of_preTimers {m₀ m m' : KernelData}
    (times : TimersExpired m₀ m) (hk : KernelKept m m') : KernelKept m₀ m' := by
  obtain ⟨t, task, ph, k, cur, found, after_, eq, other, orig⟩ := hk
  have rest := timers_rest times
  have cur0 : m₀.current = some t := by
    have hcur : m.current = m₀.current := by simpa using congrArg KernelData.current rest
    rw [← hcur]; exact cur
  have tasksEq : m.tasks = m₀.tasks := by simpa using congrArg KernelData.tasks rest
  have found0 : m₀.task? t = some task := by
    change m₀.tasks.get? t = some task; rw [← tasksEq]; exact found
  have spacesEq : m.spaces = m₀.spaces := by simpa using congrArg KernelData.spaces rest
  have mspaceEq : Memory.space m = Memory.space m₀ := congrArg (·.getD {}) times.memory.1
  have timesAll : TimersExpired (m₀.setTask t { task with phase := ph }) k :=
    timers_append (timers_setTask times) after_
  refine ⟨t, task, ph, k, cur0, found0, timesAll, eq, ?_, ?_⟩
  · intro sid hne
    have hsp := other sid hne
    change m'.spaces.get? sid = m₀.spaces.get? sid
    rw [← spacesEq]; exact hsp
  · intro x mp hmp htr
    obtain ⟨old, hold, horg⟩ := orig x mp hmp htr
    rw [mspaceEq] at hold
    exact ⟨old, hold, horg⟩

private theorem memByte_sameMem {a b : KernelData} (same : SameMem a b) (p : BitVec 64) :
    memByte b p = memByte a p := by
  have w := same.load p 8
  have h0 := memByte_of_memLoad_eq w 0 (by decide)
  simpa using h0

private theorem heapPost_of_preTimers {c : HeapCall} {m : KernelData}
    {o : CFG.Output Value KernelData Reg.count} {J : HeapState} {depth : Nat} {req : Option Nat}
    (times : TimersExpired c.call.mem m)
    (hp : HeapPost { c with call := { c.call with mem := m } } o J depth req) :
    HeapPost c o J depth req := by
  have sm := timers_sameMem times
  have ret0 : c.call.Returns o := by
    obtain ⟨htag, hsp, hcs⟩ := hp.returns
    refine ⟨?_, hsp, hcs⟩
    change o.tag = some ⟨64, memLoad c.call.mem c.call.rsp 64⟩
    rw [← sm.load]; exact htag
  have keep0 : BytesKept c.call.mem o.store c.keep := fun r hr i hi =>
    (hp.keep r hr i hi).trans (memByte_sameMem sm _)
  have frame0 : HeapFrame c c.call.mem o.store J depth :=
    ⟨fun x hx => (hp.frame.mappings x hx).trans (congrArg (fun sp => sp.mappingAt? x) sm.mspace),
     fun x hlt off out => (hp.frame.bytes x hlt off out).trans (memByte_sameMem sm _),
     ⟨hp.frame.files.1.trans sm.files,
      fun p hp' off hoff => (hp.frame.files.2 p (sm.files.symm ▸ hp') off hoff).trans
        (congrArg (fun b => b.read p off) times.memory.2.1)⟩,
     kernelKept_of_preTimers times hp.frame.kernel⟩
  exact ⟨ret0, hp.inv, hp.inj, hp.errno, keep0, frame0, hp.sys, hp.dataBase,
    hp.keepAfterAtLeastOne, hp.df, hp.charge, hp.cold⟩

private theorem callers_length_le {P : Sym → Prop} {outer stk : List (Frame KernelData)}
    (h : Callers P outer stk) : outer.length ≤ stk.length := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => simp only [List.length_cons]; omega

private theorem noEntry_step {l ds now} {d : Decision}
    (prior : OrdinaryTravel.NoEntry l ds now) (cur : ¬ publicAt l now) :
    OrdinaryTravel.NoEntry l ds (now ++ [d]) := by
  intro e lo hi lt
  simp only [List.length_append, List.length_singleton] at lt
  have leNow : e <+: now := List.prefix_of_prefix_length_le hi ⟨[d], rfl⟩ (by omega)
  by_cases heq : e.length = now.length
  · obtain rfl := leNow.eq_of_length_le (by omega)
    exact cur
  · exact prior e lo leNow (by omega)

private theorem notPublic_of_user {l ds start outer now x u}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (run : Running x l.tid u) (safe : u.fn ≠ "malloc" ∧ u.fn ≠ "free") :
    ¬ publicAt l now := by
  rintro ⟨pc, n, atPc, req⟩
  have hpc := (w.interiorPC inside).2 run
  have hrip : (atPrefix l now).RIP = pc := atPc.rip
  rw [hrip] at hpc
  have hne : pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127 :=
    ⟨hpc.1, hpc.2.1, hpc.2.2.2.2 safe.2⟩
  unfold publicRequest at req
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at req
  exact nomatch req

private theorem notPublic_of_pending {l ds start outer now x f site cont stk regs}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (pend : PendingCall x l.tid f site cont stk regs) :
    ¬ publicAt l now := by
  rintro ⟨pc, n, atPc, req⟩
  cases w.location inside with
  | user run _ => cases pend.position.symm.trans run.position
  | pending _ _ _ kpc =>
    have hk : pc = Machine.syscallEntry :=
      atPc.rip.symm.trans ((congrArg (fun s : KernelState => s.RIP) inside.physical.2).trans kpc)
    rw [hk] at req
    unfold publicRequest at req
    simp only [show (Machine.syscallEntry = (0x40639d : BitVec 64)) ↔ False by decide,
      show (Machine.syscallEntry = (0x406040 : BitVec 64)) ↔ False by decide,
      show (Machine.syscallEntry = (0x406127 : BitVec 64)) ↔ False by decide, ↓reduceIte] at req
    exact nomatch req

private theorem noReturn_of_noEntry {l ds now}
    (closed : heapCallsClosed l ds) (hpre : ds <+: now) (noEnt : OrdinaryTravel.NoEntry l ds now) :
    ∃ turns, now = ds ++ turns ∧ NoReturn l ds turns := by
  obtain ⟨turns, rfl⟩ := hpre
  refine ⟨turns, rfl, ?_⟩
  have out : OrdinaryTravel.OutsideHeap l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    closed e sub lt ⟨pc, n, at_, req⟩
  exact OrdinaryTravel.noReturn noEnt out.noCrossing

private theorem closed_of_noEntry {l ds now}
    (closed : heapCallsClosed l ds) (hpre : ds <+: now) (noEnt : OrdinaryTravel.NoEntry l ds now) :
    heapCallsClosed l now := by
  have out : OrdinaryTravel.OutsideHeap l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    closed e sub lt ⟨pc, n, at_, req⟩
  have out' := out.travel hpre noEnt
  exact fun e sub lt ⟨pc, n, at_, req⟩ => out' e sub lt ⟨pc, n, at_, req⟩

private theorem interior_startPhysical {l : Launch} {entry start outer now x}
    (inside : AllocatorInterior l instrs entry start outer now x) :
    (Ladder.trace P l.initial entry).ending = .exhausted ∧ atPrefix l entry = start.machine := by
  induction inside with
  | entryState ex at_ => exact ⟨ex, at_⟩
  | step _ _ _ ih => exact ih

private theorem returnThread_unique {outer o1 o2 u}
    (r1 : ReturnThread image outer o1 u) (r2 : ReturnThread image outer o2 u) : o1 = o2 := by
  obtain ⟨F1, hF1, _, _, hfin1⟩ := r1
  obtain ⟨F2, hF2, _, _, hfin2⟩ := r2
  cases Option.some.inj (hF1.symm.trans hF2)
  have h := hfin1.symm.trans hfin2
  cases h; rfl

private theorem returnThread_append {o u} {outer : List (Frame KernelData)}
    (ret : ReturnThread image [] o u) :
    ReturnThread image outer o (u.withStack (u.stack ++ outer)) := by
  obtain ⟨F, hF, hlast, hstk, hfin⟩ := ret
  exact ⟨F, hF, hlast, by simp [hstk], hfin⟩

private theorem not_returnThread_of_shifted_bare_next {t u actual : Thread KernelData}
    {outer : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    (loc : ExpiryLocal image.code t.cursor.body)
    (inst : t.step image = .next u)
    (shift : Shifted (t.withStack (t.stack ++ outer)) actual)
    (ret : ReturnThread image outer o actual) : False := by
  obtain ⟨k, times, rfl⟩ := shift
  obtain ⟨F, hF, hlast, hstk, hfin⟩ := ret
  change t.stack ++ outer = outer at hstk
  have hnil : t.stack = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hstk; simp only [List.length_append] at this; omega)
  have shiftBare : Shifted t (t.withStore k) := ⟨k, times, rfl⟩
  obtain ⟨u', hstep', _⟩ := shiftBare.next loc inst
  change (t.withStore k).cursor.finish (dialect image.code) = .returned o at hfin
  have hdone : (t.withStore k).step image = .done o := by
    rw [Thread.step_last (t := t.withStore k) hF hlast]
    change Thread.transfer image t.fn t.label t.stack ((t.withStore k).cursor.finish (dialect image.code)) = _
    rw [hnil, hfin]; rfl
  rw [hdone] at hstep'; contradiction

private theorem not_returnThread_of_shifted_next {t u actual : Thread KernelData}
    {outer : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    (locAct : ExpiryLocal image.code actual.cursor.body)
    (inst : t.step image = .next u)
    (shift : Shifted (t.withStack (t.stack ++ outer)) actual)
    (ret : ReturnThread image outer o actual) : False := by
  have locBare : ExpiryLocal image.code t.cursor.body := by
    obtain ⟨_, _, rfl⟩ := shift; exact locAct
  exact not_returnThread_of_shifted_bare_next locBare inst shift ret

private theorem shifted_returnedStore {src actual : Thread KernelData}
    {outer : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    (locAct : ExpiryLocal image.code actual.cursor.body)
    (shift : Shifted (src.withStack (src.stack ++ outer)) actual)
    (ret : ReturnThread image [] o src) :
    ∃ k, TimersExpired o.store k ∧ ReturnThread image outer { o with store := k } actual := by
  have locSrc : ExpiryLocal image.code (src.withStack (src.stack ++ outer)).cursor.body := by
    obtain ⟨_, _, rfl⟩ := shift; exact locAct
  exact shift.returnedStore locSrc (returnThread_append ret)

private theorem not_returnThread_of_kernel {t : Thread KernelData} {args k cont outer o}
    (hstep : t.step image = .kernel args k cont) (ret : ReturnThread image outer o t) : False := by
  have hret := ret.step
  rw [hstep] at hret
  cases outer with
  | nil => simp [Thread.ret] at hret
  | cons fr rest =>
    cases fr with
    | call f b expected =>
      rw [Thread.ret_call] at hret
      split at hret
      · cases h : Thread.enter image f b o.values o.store rest <;> (rw [h] at hret; cases hret)
      · cases hret
    | restorer =>
      simp only [Thread.ret] at hret
      cases htag : o.tag with
      | none => rw [htag] at hret; cases hret
      | some tag =>
        simp only [htag] at hret
        cases h : Thread.enterAt image (Value.get 64 tag) o.values o.store rest <;> (rw [h] at hret; cases hret)
    | signal _ => cases hret

private theorem shifted_trigger {l : Launch} {x y src actual file answers}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid actual)
    (shift : Shifted src actual)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    Running y l.tid (actual.withStore y.machine.external) ∧
      Shifted src (actual.withStore y.machine.external) := by
  rcases ag.trigger_every file answers with rej | ⟨_, st, dl, tm, found, target, armed, next, _⟩
  · rw [rej] at go; contradiction
  rw [next] at go; cases go
  have store := (running_relation ag run).store
  have run' := run.expired file st dl tm
  have hshift := shift.afterTimer tm (store.symm ▸ found) target armed
  rw [store] at hshift
  exact ⟨run', hshift⟩

private theorem reject_user_nonRun {l : Launch} {x y u d}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u)
    (only : OnlyTask x.machine l.tid) (cf : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    (∃ input, d = .run input) ∨
    (d = .schedule l.tid ∧ y = x) ∨
    (∃ file answers, d = .trigger file answers) := by
  obtain ⟨task, found, user⟩ := run.user
  cases d with
  | run input => exact .inl ⟨input, rfl⟩
  | schedule tid =>
    by_cases htid : tid = l.tid
    · subst htid
      rw [ag.schedule_current run.current found (.inl user)] at go; cases go
      exact .inr (.inl ⟨rfl, rfl⟩)
    · have absent : x.machine.external.task? tid = none := by
        cases h : x.machine.external.task? tid with
        | none => rfl
        | some t => exact (htid (only _ _ h)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
  | trigger file answers => exact .inr (.inr ⟨file, answers, rfl⟩)
  | reply answers => rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | resume tid answers =>
    have rej := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) tid answers (by
      intro task' looked _ _ blocked
      obtain rfl := only tid task' looked
      rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
    rw [vm_reject rej] at go; contradiction
  | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid cf.zombies)] at go; contradiction
  | network id ev => rw [vm_reject (engine_network_absent id ev (cf.socketAbsent id))] at go; contradiction
  | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim

private theorem step_nonHeap_succ {l ds start outer now x y d n src u next actual}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (run : Running x l.tid actual) (shift : Shifted src actual)
    (safe : src.fn ≠ "malloc" ∧ src.fn ≠ "free")
    (inst : src.step image = .next u) (_rest : NonHeapSteps n u next)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    ¬ publicAt l now ∧
      ((d = .schedule l.tid ∧ y = x ∧ Running y l.tid actual ∧ Shifted src actual) ∨
       (∃ file answers, d = .trigger file answers ∧
         Running y l.tid (actual.withStore y.machine.external) ∧
         Shifted src (actual.withStore y.machine.external)) ∨
       (∃ input actual', d = .run input ∧ Running y l.tid actual' ∧ Shifted u actual')) := by
  have ag := w.agrees inside
  have only := w.onlyTask inside
  have cf := w.callFacts inside
  have actSafe : actual.fn ≠ "malloc" ∧ actual.fn ≠ "free" := by
    obtain ⟨_, _, rfl⟩ := shift; exact safe
  have notPub : ¬ publicAt l now := notPublic_of_user w inside run actSafe
  refine ⟨notPub, ?_⟩
  rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
  · have locSrc : ExpiryLocal code src.cursor.body := by
      have hloc := w.runningLocal inside run
      obtain ⟨_, _, rfl⟩ := shift; exact hloc
    obtain ⟨actual', hact, shift'⟩ := shift.next locSrc inst
    obtain ⟨z, hgo, run', _⟩ := instrs.run_step hact ag run input
    rw [go] at hgo; cases hgo
    exact .inr (.inr ⟨input, actual', rfl, run', shift'⟩)
  · exact .inl ⟨rfl, rfl, run, shift⟩
  · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
    exact .inr (.inl ⟨file, answers, rfl, run', shift'⟩)

private theorem fcloseEntrySp {l : Launch} {start : VM.State image} {args outer t}
    (enter : Thread.enterFn image "fclose" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) :
    Llama2c.word args 4 = reg start.machine .rsp := by
  rw [Thread.enterFn_of_func Fclose.lookup] at enter; cases enter
  have rel := running_relation ag run
  exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
    (by change (4, 4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2

private theorem freeEntryFacts {l : Launch} {dsF : List Decision} {xF : VM.State image}
    {args : Regs} {outer : List (Frame KernelData)} {tF : Thread KernelData}
    (enter : Thread.enterFn image "free" args xF.machine.external outer = some tF)
    (ag : Agrees instrs.lifting xF) (run : Running xF l.tid tF)
    (ex : (Ladder.trace P l.initial dsF).ending = .exhausted)
    (atF : atPrefix l dsF = xF.machine) :
    AtPC l (atPrefix l dsF) 0x406127 ∧ Llama2c.word args 4 = reg xF.machine .rsp := by
  rw [Thread.enterFn_of_func freeLookup] at enter; cases enter
  have rel := running_relation ag run
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  have hent : image.entry "free" = some ⟨Fn.free.fn, place_free⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.free.fn, place_free⟩)
      (i := entries.findIdx (fun e => e.fn.name == "free")) rfl
  cases Option.some.inj (found.symm.trans hent)
  have hrip : xF.machine.RIP = 0x406127 := rip
  have hsp : Llama2c.word args 4 = reg xF.machine .rsp :=
    congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.free.live 0); decide +kernel)).2
  exact ⟨⟨⟨dsF, ex, rfl⟩, atF ▸ run.current, atF ▸ run.user, atF ▸ hrip⟩, hsp⟩

private theorem fcloseResumeAtRet {l : Launch} {dsR : List Decision} {y : VM.State image}
    {b : Nat} {body : Placement → Body KernelData} {vals : Regs} {m : KernelData}
    {outer : List (Frame KernelData)} {pcExpected : Ptr}
    (hPc : place_fclose.pc Fn.fclose.fn.code (Fn.fclose.fn.code.firsts.get b + 0) = pcExpected)
    (hSpLive : (4, 4) ∈ instrs.knows (Fclose.block b body vals m outer))
    (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (Fclose.block b body vals m outer))
    (ex : (Ladder.trace P l.initial dsR).ending = .exhausted)
    (atR : atPrefix l dsR = y.machine) :
    AtPC l (atPrefix l dsR) pcExpected ∧
      reg (atPrefix l dsR) .rsp = Llama2c.word vals 4 ∧
      m = y.machine.external := by
  have rel := running_relation ag run
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  have hent : image.entry "fclose" = some ⟨Fn.fclose.fn, place_fclose⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fclose.fn, place_fclose⟩)
      (i := entries.findIdx (fun e => e.fn.name == "fclose")) rfl
  cases Option.some.inj (found.symm.trans hent)
  have hrip : y.machine.RIP = pcExpected := rip.trans hPc
  have hsp : Llama2c.word vals 4 = reg y.machine .rsp :=
    congrArg (Value.get 64) (rel.boundary.at_knows 4 4 hSpLive).2
  exact ⟨⟨⟨dsR, ex, rfl⟩, atR ▸ run.current, atR ▸ run.user, atR ▸ hrip⟩,
    atR ▸ hsp.symm, rel.store⟩

private theorem libcFreeRip_ne_getln {l : Launch} {x : VM.State image} {t : Thread KernelData}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (hfn : t.fn = "__libc_free") :
    x.machine.RIP ≠ Fclose.Hook.getln.pc := by
  obtain ⟨e, found, rip⟩ := (running_relation ag run).boundary.rip
  rw [hfn] at found
  have hent : image.entry "__libc_free" = some ⟨Fn.__libc_free.fn, place___libc_free⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__libc_free.fn, place___libc_free⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__libc_free")) rfl
  cases Option.some.inj (found.symm.trans hent)
  let j := Fn.__libc_free.fn.code.firsts.get t.label + t.index
  have hcheck : (0 :: ProvableZdr.Linux.Decode.tableVals Fn.__libc_free.fn.code.offsets).all
      (fun off => (place___libc_free.base + BitVec.ofNat 64 off) != Fclose.Hook.getln.pc) = true := by
    decide +kernel
  have hne := List.all_eq_true.mp hcheck _ (List.mem_cons.mpr (ProvableZdr.Linux.Decode.get_mem_vals _ j))
  change x.machine.RIP = place___libc_free.base + BitVec.ofNat 64 (Fn.__libc_free.fn.code.offsets.get j) at rip
  rw [rip]
  exact bne_iff_ne.mp hne

private theorem nativeReplies_start_eq {l ds acc} (h : NativeReplies l ds ds acc) : acc = [] := by
  cases h with
  | start => rfl
  | step prior _ =>
    have hle := prior.prefix.length_le
    simp only [List.length_append, List.length_singleton] at *
    omega

private theorem nativeReplies_step_inv {l ds prev d acc}
    (hpre : ds <+: prev) (h : NativeReplies l ds (prev ++ [d]) acc) :
    ∃ acc0, NativeReplies l ds prev acc0 ∧ acc = replyAfter acc0 (atPrefix l prev) d := by
  generalize hcur : prev ++ [d] = cur at h
  cases h with
  | start =>
    have hle := hpre.length_le
    have hlen := congrArg List.length hcur
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  | @step now' _ prior d' =>
    have hlen : prev.length = now'.length := by
      have := congrArg List.length hcur
      simp only [List.length_append, List.length_singleton] at this
      omega
    have ⟨hp, hd⟩ := List.append_inj hcur hlen
    cases hd
    subst hp
    exact ⟨_, prior, rfl⟩

private theorem nativeReplies_exists_aux (l : Launch) (ds cur p : List Decision)
    {acc : List (KernelState × Decision)} (h : NativeReplies l ds cur acc) :
    ∃ acc', NativeReplies l ds (cur ++ p) acc' := by
  induction p generalizing cur acc with
  | nil => exact ⟨acc, by simpa using h⟩
  | cons d rest ih =>
    obtain ⟨acc', h'⟩ := ih (cur ++ [d]) (h.step d)
    exact ⟨acc', by simpa [List.append_assoc] using h'⟩

private theorem nativeReplies_exists (l : Launch) (ds p : List Decision) :
    ∃ rs, NativeReplies l ds (ds ++ p) rs :=
  nativeReplies_exists_aux l ds ds p .start

private theorem samePop {l caller entry e now} (original : FreeEntryAt l caller entry entry)
    (alias_ : FreeEntryAt l caller entry e) : poppedAt l e now ↔ poppedAt l entry now := by
  unfold poppedAt
  rw [Epilogue.loadSaved alias_.word_, Epilogue.loadSaved (v := caller) original.word_, alias_.sp]

private theorem allocatorInterior_prefix {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) :
    ∀ {e}, entry <+: e → e <+: now → ∃ z, AllocatorInterior l instrs entry start stack e z := by
  induction inside with
  | entryState ex at_ =>
    intro e h1 h2
    obtain rfl := h1.eq_of_length_le h2.length_le
    exact ⟨_, .entryState ex at_⟩
  | @step prev y z d prior hnot hgo ih =>
    intro e h1 h2
    by_cases hlen : e.length = (prev ++ [d]).length
    · obtain rfl := h2.eq_of_length_le (by omega)
      exact ⟨z, prior.step hnot hgo⟩
    · have hle : e <+: prev := List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ (by
        have := h2.length_le; simp only [List.length_append, List.length_singleton] at hlen this; omega)
      exact ih h1 hle

private theorem heapCallsClosed_of_free {l caller dsStart finish}
    (closedStart : heapCallsClosed l dsStart)
    (hpre : dsStart <+: finish)
    (orig : FreeEntryAt l caller dsStart dsStart)
    (pop : poppedAt l dsStart finish)
    (allPub : ∀ e, dsStart <+: e → e <+: finish → e.length < finish.length →
      publicAt l e → FreeEntryAt l caller dsStart e) :
    heapCallsClosed l finish := by
  intro e he hltE hpub
  by_cases hbefore : e.length < dsStart.length
  · obtain ⟨seen, h1, h2, hpop⟩ :=
      closedStart e (List.prefix_of_prefix_length_le he hpre (by omega)) hbefore hpub
    exact ⟨seen, h1, h2.trans hpre, hpop⟩
  · have hdsLe : dsStart <+: e := List.prefix_of_prefix_length_le hpre he (by omega)
    have halias := allPub e hdsLe he hltE hpub
    exact ⟨finish, he, List.prefix_refl _, (samePop orig halias).mpr pop⟩

private theorem replyAfter_cons (e : KernelState × Decision) (rs : List (KernelState × Decision))
    (s : KernelState) (d : Decision) :
    e :: replyAfter rs s d = replyAfter (e :: rs) s d := by
  cases d <;> rfl

/-! ## 4. Stage machine for `fclose` -/

/-- Bundled receipts collected once `free(NULL)` returns to `fclose` b21. -/
private structure NullFreeReceipts (l : Launch) (ds : List Decision) (a : Fclose.Context) where
  dsNull : List Decision
  dsNullRet : List Decision
  midAct : Fclose.Out
  closeEv : Fopen.Event
  closedAct : Fclose.Timer.Closed a l.tid midAct [closeEv]
  room : Fclose.ReleaseRoom a.caller midAct.store a.previous a.next a.head
  innerNull : Call
  outNull : Fclose.Out
  w20 : Regs
  hookNull : Fclose.HookArgs .getln a.caller (Fclose.unlocked a.caller midAct.store a.previous a.next a.head) w20 innerNull
  live20 : Fclose.Live a.caller w20
  bp20 : Llama2c.word w20 5 = 0
  dfNull : innerNull.args[22] = a.caller.args[22]
  retNullO : innerNull.Returns outNull
  dfOutNull : outNull.values[22] = innerNull.args[22]
  noRetBefore : ∃ turns, dsNull = ds ++ turns ∧ NoReturn l ds turns
  retCallNull : ReturnedCall l dsNull dsNullRet none
  closedNullRet : heapCallsClosed l dsNullRet
  timesNullStart : TimersExpired innerNull.mem (atPrefix l dsNull).external
  timesNullRet : TimersExpired innerNull.mem (atPrefix l dsNullRet).external

/-- Bundled receipts collected once `free(fp)` returns to `fclose` b22. -/
private structure FileFreeReceipts (l : Launch) (ds : List Decision) (a : Fclose.Context) where
  nr : NullFreeReceipts l ds a
  dsFree : List Decision
  dsFreeRet : List Decision
  J' : HeapState
  innerFileNom : Call
  outFile : Fclose.Out
  hookFile : Fclose.HookArgs .file a.caller (Fclose.dropped a.caller nr.midAct.store a.previous a.next a.head) nr.outNull.values innerFileNom
  hpFile : HeapPre (a.heap innerFileNom) innerFileNom.args innerFileNom.mem Mallocng.freeScratch none
  freePost : HeapPost (a.heap innerFileNom) outFile J' Mallocng.freeScratch none
  noRetMid : ∃ turns, dsFree = nr.dsNullRet ++ turns ∧ NoReturn l nr.dsNullRet turns
  retCallFile : ReturnedCall l dsFree dsFreeRet none
  closedFreeRet : heapCallsClosed l dsFreeRet
  timesFreeStart : TimersExpired innerFileNom.mem (atPrefix l dsFree).external
  storeFreeRet : outFile.store = (atPrefix l dsFreeRet).external

/-- Public outcome at `fclose`'s first matching outer RET `finish = (ds ++ q) ++ [.run i]`. -/
def FcloseWalkOutcome (l : Launch) (ds finish : List Decision) (a : Fclose.Context)
    (out : Fclose.Out) (J' : HeapState) : Prop :=
  ∃ (dsNull dsNullRet dsFree dsFreeRet : List Decision)
    (innerNull innerFileNom : Call) (outFile : Fclose.Out),
    innerFileNom.mem = memStore innerNull.mem (Fclose.childSlot a.caller) Fclose.Hook.file.pc ∧
    HeapPre (a.heap innerFileNom) innerFileNom.args innerFileNom.mem Mallocng.freeScratch none ∧
    HeapPost (a.heap innerFileNom) outFile J' Mallocng.freeScratch none ∧
    (∃ turns, dsNull = ds ++ turns ∧ NoReturn l ds turns) ∧
    ReturnedCall l dsNull dsNullRet none ∧
    (∃ turns, dsFree = dsNullRet ++ turns ∧ NoReturn l dsNullRet turns) ∧
    ReturnedCall l dsFree dsFreeRet none ∧
    (∃ turns, finish = dsFreeRet ++ turns ∧ NoReturn l dsFreeRet turns) ∧
    TimersExpired innerNull.mem (atPrefix l dsNull).external ∧
    TimersExpired innerNull.mem (atPrefix l dsNullRet).external ∧
    TimersExpired innerFileNom.mem (atPrefix l dsFree).external ∧
    outFile.store = (atPrefix l dsFreeRet).external ∧
    TimersExpired outFile.store out.store ∧
    heapCallsClosed l finish

private inductive FcloseStage (l : Launch) (ds : List Decision) (start : VM.State image)
    (outer : List (Frame KernelData)) (a : Fclose.Context) :
    List Decision → VM.State image → List (KernelState × Decision) → Prop where
  | toClose {now x k srcBare actual f cb w}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare (Close.block 2 Fn.__stdio_close.b2 w (Close.saved cb) [Fclose.frame 3 Fclose.closePC]))
      (flush : Fclose.Child a.caller f (Fclose.pushed a.caller) Fclose.flushPC)
      (close : Fclose.Child a.caller cb (Fflush.emptyStore f) Fclose.closePC)
      (bp : Llama2c.word cb.args 5 = 0) (dfCb : cb.args[22] = a.caller.args[22])
      (nr : callNumber w = 3) (arg : (callArguments w).arg1 = (a.cb cb).fd.signExtend 64)
      (sp : Llama2c.word w 4 = cb.rsp - 8) (abi : CalleeSavedKept cb.args w) (dfReq : w[22] = cb.args[22])
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FcloseStage l ds start outer a now x []
  | pendingClose {now x f cb w regs mCall}
      (call : CallAt instrs.lifting l.tid w (Fn.__stdio_close.ir place___stdio_close) "__stdio_close" 2 3
        (Fclose.frame 3 Fclose.closePC :: outer) (TimersExpired (Close.saved cb)) x regs mCall)
      (flush : Fclose.Child a.caller f (Fclose.pushed a.caller) Fclose.flushPC)
      (close : Fclose.Child a.caller cb (Fflush.emptyStore f) Fclose.closePC)
      (bp : Llama2c.word cb.args 5 = 0) (dfCb : cb.args[22] = a.caller.args[22])
      (nr : callNumber w = 3) (arg : (callArguments w).arg1 = (a.cb cb).fd.signExtend 64)
      (sp : Llama2c.word w 4 = cb.rsp - 8) (abi : CalleeSavedKept cb.args w) (dfReq : w[22] = cb.args[22])
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FcloseStage l ds start outer a now x []
  | closeTail {now x k srcBare actual uEndBare f cb mStart midNom closeEv}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ (Fclose.frame 3 Fclose.closePC :: outer))) actual)
      (steps : NonHeapSteps k srcBare uEndBare) (ret : ReturnThread image [] midNom uEndBare)
      (uSafe : uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free")
      (flush : Fclose.Child a.caller f (Fclose.pushed a.caller) Fclose.flushPC)
      (close : Fclose.Child a.caller cb (Fflush.emptyStore f) Fclose.closePC)
      (bp : Llama2c.word cb.args 5 = 0) (dfCb : cb.args[22] = a.caller.args[22])
      (expStart : TimersExpired (Close.saved cb) mStart)
      (postFrom : Close.TimerPostFrom (a.cb cb) mStart midNom [closeEv])
      (rec : CallRecord.Completed l.tid 3 ((BitVec.ofNat 32 a.kind.fd).signExtend 64) 0 closeEv)
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FcloseStage l ds start outer a now x [closeEv]
  | toNullFree {now x k srcBare actual uNull midAct closeEv innerNull w20}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uNull) (hkPos : 0 < k)
      (entNull : Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc] = some uNull)
      (closedAct : Fclose.Timer.Closed a l.tid midAct [closeEv])
      (room : Fclose.ReleaseRoom a.caller midAct.store a.previous a.next a.head)
      (hookNull : Fclose.HookArgs .getln a.caller (Fclose.unlocked a.caller midAct.store a.previous a.next a.head) w20 innerNull)
      (live20 : Fclose.Live a.caller w20) (bp20 : Llama2c.word w20 5 = 0)
      (nullArg : Llama2c.word innerNull.args 7 = 0) (retNull : innerNull.Returnable)
      (guardNull : innerNull.ret = Fclose.Hook.getln.pc) (dfNull : innerNull.args[22] = a.caller.args[22])
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FcloseStage l ds start outer a now x [closeEv]
  | atNullFreeEntry {now x dsNull actual uNull midAct closeEv innerNull w20}
      (run : Running x l.tid actual)
      (shift : Shifted (uNull.withStack (uNull.stack ++ outer)) actual)
      (entNull : Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc] = some uNull)
      (closedAct : Fclose.Timer.Closed a l.tid midAct [closeEv])
      (room : Fclose.ReleaseRoom a.caller midAct.store a.previous a.next a.head)
      (hookNull : Fclose.HookArgs .getln a.caller (Fclose.unlocked a.caller midAct.store a.previous a.next a.head) w20 innerNull)
      (live20 : Fclose.Live a.caller w20) (bp20 : Llama2c.word w20 5 = 0)
      (nullArg : Llama2c.word innerNull.args 7 = 0) (retNull : innerNull.Returnable)
      (guardNull : innerNull.ret = Fclose.Hook.getln.pc) (dfNull : innerNull.args[22] = a.caller.args[22])
      (origNull : FreeEntryAt l Fclose.Hook.getln.pc dsNull dsNull)
      (rspNull : reg (atPrefix l dsNull) .rsp = innerNull.rsp)
      (openNull : OpenHeapCall l (freeKey Fclose.Hook.getln.pc dsNull) now)
      (allPubNull : ∀ e, dsNull <+: e → e <+: now → e.length < now.length →
        publicAt l e → FreeEntryAt l Fclose.Hook.getln.pc dsNull e)
      (noRetBefore : ∃ turns, dsNull = ds ++ turns ∧ NoReturn l ds turns)
      (closedBefore : heapCallsClosed l dsNull)
      (timesNullStart : TimersExpired innerNull.mem (atPrefix l dsNull).external) :
      FcloseStage l ds start outer a now x [closeEv]
  | inNullFreeBody {now x dsNull k srcBare actual uEndBare outNull midAct closeEv innerNull w20}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ (Fclose.frame 21 Fclose.Hook.getln.pc :: outer))) actual)
      (steps : InSymSteps "__libc_free" k srcBare uEndBare) (ret : ReturnThread image [] outNull uEndBare)
      (closedAct : Fclose.Timer.Closed a l.tid midAct [closeEv])
      (room : Fclose.ReleaseRoom a.caller midAct.store a.previous a.next a.head)
      (hookNull : Fclose.HookArgs .getln a.caller (Fclose.unlocked a.caller midAct.store a.previous a.next a.head) w20 innerNull)
      (live20 : Fclose.Live a.caller w20) (bp20 : Llama2c.word w20 5 = 0)
      (retNull : innerNull.Returnable) (guardNull : innerNull.ret = Fclose.Hook.getln.pc)
      (dfNull : innerNull.args[22] = a.caller.args[22])
      (retNullO : innerNull.Returns outNull) (storeNullO : outNull.store = innerNull.mem)
      (dfOutNull : outNull.values[22] = innerNull.args[22])
      (origNull : FreeEntryAt l Fclose.Hook.getln.pc dsNull dsNull)
      (rspNull : reg (atPrefix l dsNull) .rsp = innerNull.rsp)
      (openNull : OpenHeapCall l (freeKey Fclose.Hook.getln.pc dsNull) now)
      (allPubNull : ∀ e, dsNull <+: e → e <+: now → e.length < now.length →
        publicAt l e → FreeEntryAt l Fclose.Hook.getln.pc dsNull e)
      (dsNullLt : dsNull.length < now.length)
      (noRetBefore : ∃ turns, dsNull = ds ++ turns ∧ NoReturn l ds turns)
      (closedBefore : heapCallsClosed l dsNull)
      (timesNullStart : TimersExpired innerNull.mem (atPrefix l dsNull).external) :
      FcloseStage l ds start outer a now x [closeEv]
  | toFileFree {now x k srcBare actual uFile innerFileNom} (nr : NullFreeReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uFile) (hkPos : 0 < k)
      (entFile : Thread.enterFn image "free" innerFileNom.args innerFileNom.mem [Fclose.frame 22 Fclose.Hook.file.pc] = some uFile)
      (hookFile : Fclose.HookArgs .file a.caller (Fclose.dropped a.caller nr.midAct.store a.previous a.next a.head) nr.outNull.values innerFileNom)
      (dfFile : innerFileNom.args[22] = a.caller.args[22])
      (dsNullRetPre : nr.dsNullRet <+: now)
      (noEnt : OrdinaryTravel.NoEntry l nr.dsNullRet now) :
      FcloseStage l ds start outer a now x [nr.closeEv]
  | inFileFree {now x dsFree xFree actualFree innerFileNom rsF} (nr : NullFreeReceipts l ds a)
      (hookFile : Fclose.HookArgs .file a.caller (Fclose.dropped a.caller nr.midAct.store a.previous a.next a.head) nr.outNull.values innerFileNom)
      (hpFile : HeapPre (a.heap innerFileNom) innerFileNom.args innerFileNom.mem Mallocng.freeScratch none)
      (footer : Fclose.FreeRoom a.caller (a.heap innerFileNom))
      (timesFree : TimersExpired innerFileNom.mem xFree.machine.external)
      (entPhys : Thread.enterFn image "free" innerFileNom.args xFree.machine.external (Fclose.frame 22 Fclose.Hook.file.pc :: outer) = some actualFree)
      (agF : Agrees instrs.lifting xFree) (runF : Running xFree l.tid actualFree)
      (onlyF : OnlyTask xFree.machine l.tid)
      (floorF : 0x401100 ≤ (reg xFree.machine .rsp).toNat)
      (sockF : ∀ id, xFree.machine.external.socket? id = none)
      (zombF : NoExternalZombie xFree.machine.external)
      (noRetMid : ∃ turns, dsFree = nr.dsNullRet ++ turns ∧ NoReturn l nr.dsNullRet turns)
      (closedFree : heapCallsClosed l dsFree)
      (fPath : AllocatorInterior l instrs dsFree xFree (Fclose.frame 22 Fclose.Hook.file.pc :: outer) now x)
      (fLog : NativeReplies l dsFree now rsF) :
      FcloseStage l ds start outer a now x (nr.closeEv :: rsF)
  | afterFileFree {now x k srcBare actual uEndBare outFinal rsF} (R : FileFreeReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uEndBare) (ret : ReturnThread image [] outFinal uEndBare)
      (hfnEnd : uEndBare.fn = "fclose")
      (storeFinal : outFinal.store = R.outFile.store)
      (dsFreeRetPre : R.dsFreeRet <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.dsFreeRet now) :
      FcloseStage l ds start outer a now x (R.nr.closeEv :: rsF)

/-! ## 5. Stage advancement, `retOutside`, and walk receipts -/

private theorem freeEntryAt_from_shifted {l dsNull now x uNull actual outer caller} {innerNull : Call}
    (ex : (Ladder.trace P l.initial now).ending = .exhausted)
    (atNow : atPrefix l now = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid actual)
    (shift : Shifted (uNull.withStack (uNull.stack ++ outer)) actual)
    (entNull : Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 caller] = some uNull)
    (retNull : innerNull.Returnable) (guardNull : innerNull.ret = caller)
    (rsp0 : reg (atPrefix l dsNull) .rsp = innerNull.rsp)
    (topNull : innerNull.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit) :
    FreeEntryAt l caller dsNull now ∧ TimersExpired innerNull.mem (atPrefix l now).external := by
  rw [Thread.enterFn_of_func freeLookup] at entNull; cases entNull
  obtain ⟨kNow, times, hactEq⟩ := shift
  have hstore : actual.cursor.store = x.machine.external := (running_relation ag run).store
  have hkEq : kNow = x.machine.external := by
    have : actual.cursor.store = kNow := by rw [hactEq]; rfl
    exact this.symm.trans hstore
  subst hkEq
  have entPhys : Thread.enterFn image "free" innerNull.args x.machine.external
      (Fclose.frame 21 caller :: outer) = some actual := by
    rw [Thread.enterFn_of_func freeLookup, hactEq]; rfl
  obtain ⟨atPc, hsp⟩ := freeEntryFacts entPhys ag run ex atNow
  have hspNow : reg (atPrefix l now) .rsp = innerNull.rsp := atNow ▸ hsp.symm
  have sm := timers_sameMem times
  have rdNow : Readable (atPrefix l now).external (reg (atPrefix l now) .rsp) 8 := by
    rw [hspNow, atNow]; exact sm.readable retNull.1
  have ldNow : memLoad (atPrefix l now).external (reg (atPrefix l now) .rsp) 64 = caller := by
    rw [hspNow, atNow, sm.load]; exact guardNull
  have hword : Composition.Word (atPrefix l now) (reg (atPrefix l now) .rsp) 8 caller.toNat :=
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.wordOfLoad rdNow (by decide) (by rw [hspNow]; exact topNull) ldNow
  exact ⟨⟨atPc, hspNow.trans rsp0.symm, hword⟩, atNow ▸ times⟩

private theorem extend_allPub {l caller dsStart now d}
    (allPub : ∀ e, dsStart <+: e → e <+: now → e.length < now.length →
      publicAt l e → FreeEntryAt l caller dsStart e)
    (hnow : publicAt l now → FreeEntryAt l caller dsStart now) :
    ∀ e, dsStart <+: e → e <+: now ++ [d] → e.length < (now ++ [d]).length →
      publicAt l e → FreeEntryAt l caller dsStart e := by
  intro e h1 h2 hlt hpub
  simp only [List.length_append, List.length_singleton] at hlt
  have hle : e <+: now := List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ (by omega)
  by_cases heq : e.length = now.length
  · obtain rfl := hle.eq_of_length_le (by omega)
    exact hnow hpub
  · exact allPub e h1 hle (by omega) hpub

private theorem step_inSym_succ {l ds start outer now x y d f src u actual}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (run : Running x l.tid actual) (shift : Shifted src actual)
    (hfn : src.fn = f) (safe : f ≠ "malloc" ∧ f ≠ "free")
    (inst : src.step image = .next u)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    ¬ publicAt l now ∧
      ((d = .schedule l.tid ∧ y = x ∧ Running y l.tid actual ∧ Shifted src actual) ∨
       (∃ file answers, d = .trigger file answers ∧
         Running y l.tid (actual.withStore y.machine.external) ∧
         Shifted src (actual.withStore y.machine.external)) ∨
       (∃ input actual', d = .run input ∧ Running y l.tid actual' ∧ Shifted u actual')) := by
  have ag := w.agrees inside
  have only := w.onlyTask inside
  have cf := w.callFacts inside
  have actSafe : actual.fn ≠ "malloc" ∧ actual.fn ≠ "free" := by
    obtain ⟨_, _, rfl⟩ := shift; change src.fn ≠ "malloc" ∧ src.fn ≠ "free"; rw [hfn]; exact safe
  have notPub : ¬ publicAt l now := notPublic_of_user w inside run actSafe
  refine ⟨notPub, ?_⟩
  rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
  · have locSrc : ExpiryLocal code src.cursor.body := by
      have hloc := w.runningLocal inside run
      obtain ⟨_, _, rfl⟩ := shift; exact hloc
    obtain ⟨actual', hact, shift'⟩ := shift.next locSrc inst
    obtain ⟨z, hgo, run', _⟩ := instrs.run_step hact ag run input
    rw [go] at hgo; cases hgo
    exact .inr (.inr ⟨input, actual', rfl, run', shift'⟩)
  · exact .inl ⟨rfl, rfl, run, shift⟩
  · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
    exact .inr (.inl ⟨file, answers, rfl, run', shift'⟩)

/-- Advance the 9-stage `fclose` automaton by one physical step strictly before
    `fclose`'s outer RET. -/
private theorem FcloseStage.step {l ds start outer a now x y d rs}
    (w : Walked fcloseClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (hready : Fclose.Timer.Ready a)
    (closed0 : heapCallsClosed l ds)
    (spStart : a.caller.rsp = reg start.machine .rsp)
    (floor : 0x401100 + 32 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (st : FcloseStage l ds start outer a now x rs)
    (before : ¬ AllocatorRetDecision l outer x d)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    FcloseStage l ds start outer a (now ++ [d]) y (replyAfter rs x.machine d) := by
  have ag := w.agrees inside
  have only := w.onlyTask inside
  have cf := w.callFacts inside
  have htopSlot : (Fclose.childSlot a.caller).toNat + 8 ≤ AddressSpace.userAddressLimit := by
    have hspEq : Fclose.childSlot a.caller = a.caller.rsp - 32 := by
      unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
    rw [hspEq, spStart]
    have hge : (32 : BitVec 64).toNat ≤ (reg start.machine .rsp).toNat := by change 32 ≤ _; omega
    rw [BitVec.toNat_sub_of_le hge]
    change (reg start.machine .rsp).toNat - 32 + 8 ≤ AddressSpace.userAddressLimit
    omega
  cases st with
  | @toClose k srcBare actual f cb wReq run shift steps flush close bp dfCb nr arg sp abi dfReq noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by
        obtain ⟨_, _, rfl⟩ := shift
        change "__stdio_close" ≠ "malloc" ∧ "__stdio_close" ≠ "free"
        decide)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨kAct, times, rfl⟩ := shift
        have hstep := closeBlock2Step wReq kAct (Fclose.frame 3 Fclose.closePC :: outer)
        have hstore : kAct = x.machine.external := (running_relation ag run).store
        obtain ⟨z, next, ag', phase, regs', pending, num, kept⟩ :=
          ag.run_call instrs run hstep Close.syscallSite input
        rw [go] at next; cases next
        have callAt : CallAt instrs.lifting l.tid wReq (Fn.__stdio_close.ir place___stdio_close)
            "__stdio_close" 2 3 (Fclose.frame 3 Fclose.closePC :: outer)
            (TimersExpired (Close.saved cb)) y regs' x.machine.external :=
          ⟨ag', pending, num, kept, phase.onlyTask only, hstore ▸ times, phase⟩
        exact .pendingClose callAt flush close bp dfCb nr arg sp abi dfReq noEnt'
      · exact .toClose run shift (.zero _) flush close bp dfCb nr arg sp abi dfReq noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .toClose run' shift' (.zero _) flush close bp dfCb nr arg sp abi dfReq noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .toClose run' shift' (.succ safe inst rest) flush close bp dfCb nr arg sp abi dfReq noEnt'
      · exact .toClose run' shift' (.succ safe inst rest) flush close bp dfCb nr arg sp abi dfReq noEnt'
      · exact .toClose run' shift' rest flush close bp dfCb nr arg sp abi dfReq noEnt'
  | @pendingClose f cb wReq regs mCall call flush close bp dfCb nr arg sp abi dfReq noEnt =>
    have notPub := notPublic_of_pending w inside call.pending
    have noEnt' := noEntry_step (d := d) noEnt notPub
    rcases call.pending.any call.agrees d with rej | ⟨rfl, same⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, _, noNext⟩
    · rw [rej] at go; contradiction
    · rw [same] at go; cases go
      exact .pendingClose call flush close bp dfCb nr arg sp abi dfReq noEnt'
    · -- Reply to `SYS_close` (replaying `CloseTimerCall.lean:44-74`)
      have readyCl := hready.close f cb flush close
      obtain ⟨fd, rsp, kept, dfCap⟩ := Close.capture call.live
      have num := call.number.trans nr
      have actual := fd.trans arg
      have pre := readyCl.pending call.ready call.phase call.pending.current actual
      rcases Close.pendingResult cb (Fclose.frame 3 Fclose.closePC :: outer) call.agrees call.pending
          pre.quiet num pre.ready pre.lowFd pre.live pre.handler answers
          (rsp.trans sp) (abi.trans kept) pre.rd pre.wr pre.ret pre.tag readyCl.ret.2 pre.apart with
        no | ⟨outK, scope, state, eff, regs', resume, table, tty, fs, space, backing, oNom,
          execSteps, returned, zero, store⟩
      · rw [no] at go; contradiction
      · cases resume.step.symm.trans go
        obtain ⟨task, ref, found, number, arguments⟩ := call.pending.madeCall
        have made : MadeCall x.machine 3 (· = callArguments regs) :=
          ⟨task, ref, found, number.trans num, arguments⟩
        have allowed : Spec.Llama2c.ttyArgsOk 3 (callArguments regs) = true := by
          change Spec.Llama2c.fdIn (callArguments regs).arg1 [3, 4] = true
          rw [actual]; rcases readyCl.allowed with eq | eq <;> rw [eq] <;> decide
        have dfOut : oNom.values[22] = cb.args[22] :=
          (Musl.Stdio.Direction.within (f := "__stdio_close") (b := 3) (by decide)
            (by rw [Thread.enter_of_func Close.lookup]; rfl) execSteps).trans
            ((regs'.2 22 (by decide) (by decide) (by decide) (by decide)).trans (dfCap.trans dfReq))
        let closeEv : Fopen.Event := (x.machine, .reply answers)
        have hrec : CallRecord.Completed l.tid 3 ((BitVec.ofNat 32 a.kind.fd).signExtend 64) 0 closeEv :=
          actual ▸ Close.completed call.pending pre.quiet pre.ready.kvm num allowed eff resume.step
        have postFrom : Close.TimerPostFrom (a.cb cb) mCall oNom [closeEv] :=
          ⟨returned, zero, x.machine, answers, l.tid, callArguments regs, outK, y.machine.external,
            rfl, call.pending.current, call.phase, made, actual, allowed, eff, resume.store,
            table, tty, fs, space, backing, store, hrec, dfOut⟩
        have ent3 : Thread.enter image "__stdio_close" 3 scope y.machine.external [] =
            some (Close.block 3 Fn.__stdio_close.b3 scope y.machine.external []) := by
          rw [Thread.enter_of_func Close.lookup]; rfl
        have hok3 : WorldOk calleeWorld (Close.block 3 Fn.__stdio_close.b3 scope y.machine.external []) :=
          world_enter calleeWorld_closed (f := "__stdio_close") (b := 3) (s := []) rfl trivial ent3
        obtain ⟨k3, uEndBare, nhs3, ret3, hu3⟩ :=
          nonHeapSteps_of_execWithin_world calleeWorld_noHeap calleeWorld_closed calleeWorld_entry0 execSteps hok3
        have run3 : Running y l.tid ((Close.block 3 Fn.__stdio_close.b3 scope y.machine.external []).withStack
            ((Close.block 3 Fn.__stdio_close.b3 scope y.machine.external []).stack ++
              (Fclose.frame 3 Fclose.closePC :: outer))) := resume.running
        change FcloseStage l ds start outer a (now ++ [.reply answers]) y [closeEv]
        exact .closeTail run3 (.start _) nhs3 ret3 (calleeWorld_noHeap _ _ hu3.1)
          flush close bp dfCb call.ready postFrom hrec noEnt'
    · rcases call.agrees.trigger_every file answers with rej | ⟨_, st, dl, tm, found, target, armed, next, _⟩
      · rw [rej] at go; contradiction
      rw [next] at go; cases go
      exact .pendingClose (call.expired instrs (timersExpired_expiryKeeps _) tm found target armed)
        flush close bp dfCb nr arg sp abi dfReq noEnt'
    · rw [vm_reject (engine_reap_noExternalZombie pid cf.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (cf.socketAbsent id))] at go; contradiction
    · exact (noNext y [] go).elim
  | @closeTail k srcBare actual uEndBare f cb mStart midNom closeEv
      run shift steps ret uSafe flush close bp dfCb expStart postFrom hrec noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · -- `__stdio_close` executes RET into `fclose` b3
        obtain ⟨kMid, midTimers, retMid⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        let midAct : Fclose.Out := { midNom with store := kMid }
        have closePost : Close.timerSpec.post (a.cb cb) midAct [closeEv] :=
          ⟨mStart, midNom, expStart, postFrom, midTimers, rfl⟩
        have closedAct : Fclose.Timer.Closed a l.tid midAct [closeEv] :=
          ⟨⟨f, cb, flush, close, bp, closePost⟩, ⟨closeEv, rfl, hrec⟩⟩
        obtain ⟨_, _, wrFl⟩ := hready.start.callback f flush
        have acc : Frame.accepts (some ⟨64, Fclose.closePC⟩) midAct.tag = true := by
          change Frame.accepts (some ⟨64, Fclose.closePC⟩) midNom.tag = true
          rw [postFrom.1.1, close.guard wrFl]; decide
        have hretStep : Thread.ret image (Fclose.frame 3 Fclose.closePC :: outer) midAct =
            .next (Fclose.block 3 Fn.fclose.b3 midAct.values midAct.store outer) := by
          rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]; rfl
        obtain ⟨z', hgo, run3, _⟩ := instrs.run_step (retMid.step.trans hretStep) ag run input
        rw [go] at hgo; cases hgo
        obtain ⟨rep, relRoom⟩ := hready.release l.tid midAct [closeEv] closedAct
        obtain ⟨innerNull, w20, uNull, kNull, hkPos, entNull, nhsNull, hookNull, live20, bp20Raw,
          nullArg, retNull, guardNull, dfNullRaw⟩ :=
          fcloseToNullFreeNonHeap (close.live postFrom.1) rep hready.regular postFrom.2.1 relRoom
        have bp20 : Llama2c.word w20 5 = 0 := by
          have hbpMid : Llama2c.word midNom.values 5 = 0 := by
            have := postFrom.1.2.2.2.1
            exact this.trans bp
          rw [bp20Raw]; change ((Llama2c.word midNom.values 5).setWidth 32).setWidth 64 = 0
          rw [hbpMid]; rfl
        have dfNull : innerNull.args[22] = a.caller.args[22] :=
          dfNullRaw.trans (postFrom.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans dfCb)
        have run3' : Running y l.tid ((Fclose.block 3 Fn.fclose.b3 midAct.values midAct.store []).withStack
            ((Fclose.block 3 Fn.fclose.b3 midAct.values midAct.store []).stack ++ outer)) := run3
        exact .toNullFree run3' (.start _) nhsNull hkPos entNull closedAct relRoom hookNull live20 bp20
          nullArg retNull guardNull dfNull noEnt'
      · exact .closeTail run shift (.zero _) ret uSafe flush close bp dfCb expStart postFrom hrec noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .closeTail run' shift' (.zero _) ret uSafe flush close bp dfCb expStart postFrom hrec noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst (Fclose.frame 3 Fclose.closePC :: outer)
      obtain ⟨notPub, hcases⟩ :=
        step_nonHeap_succ w inside run shift safe instOut (rest.append (Fclose.frame 3 Fclose.closePC :: outer)) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .closeTail run' shift' (.succ safe inst rest) ret uSafe flush close bp dfCb expStart postFrom hrec noEnt'
      · exact .closeTail run' shift' (.succ safe inst rest) ret uSafe flush close bp dfCb expStart postFrom hrec noEnt'
      · exact .closeTail run' shift' rest ret uSafe flush close bp dfCb expStart postFrom hrec noEnt'
  | @toNullFree k srcBare actual uNull midAct closeEv innerNull w20
      run shift steps hkPos entNull closedAct relRoom hookNull live20 bp20 nullArg retNull guardNull dfNull noEnt =>
    cases steps with
    | zero => omega
    | @succ k' _ uNext _ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .toNullFree run' shift' (.succ safe inst rest) hkPos entNull closedAct relRoom
          hookNull live20 bp20 nullArg retNull guardNull dfNull noEnt'
      · exact .toNullFree run' shift' (.succ safe inst rest) hkPos entNull closedAct relRoom
          hookNull live20 bp20 nullArg retNull guardNull dfNull noEnt'
      · cases rest with
        | zero =>
          -- Arrived at `free(NULL)` entry!
          have exNext := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
          have hpreNext : ds <+: now ++ [.run input] :=
            (Walked.prefix_of_interior inside).trans (List.prefix_append _ _)
          have agY := ag.of_step instrs.runRule go
          have hspInit : reg (atPrefix l (now ++ [.run input])) .rsp = innerNull.rsp := by
            have entNull' := entNull
            rw [Thread.enterFn_of_func freeLookup] at entNull'; cases entNull'
            obtain ⟨kNow, _, hactEq⟩ := shift'
            have hstore : actual'.cursor.store = y.machine.external := (running_relation agY run').store
            have hkEq : kNow = y.machine.external := by
              have : actual'.cursor.store = kNow := by rw [hactEq]; rfl
              exact this.symm.trans hstore
            subst hkEq
            have entPhys : Thread.enterFn image "free" innerNull.args y.machine.external
                (Fclose.frame 21 Fclose.Hook.getln.pc :: outer) = some actual' := by
              rw [Thread.enterFn_of_func freeLookup, hactEq]; rfl
            have hsp := (freeEntryFacts entPhys agY run' exNext.1 exNext.2).2.symm
            change reg (Ladder.trace P l.initial (now ++ [Decision.run input])).state .rsp = innerNull.rsp
            rw [exNext.2]; exact hsp
          obtain ⟨origNull, timesNullStart⟩ := freeEntryAt_from_shifted exNext.1 exNext.2 agY run' shift'
            entNull retNull guardNull hspInit (by rw [hookNull.sp]; exact htopSlot)
          have openNull : OpenHeapCall l (freeKey Fclose.Hook.getln.pc (now ++ [Decision.run input])) (now ++ [Decision.run input]) :=
            OpenHeapCall.start ⟨_, origNull.pc, rfl⟩ origNull.word_
          have allPubNull : ∀ e, now ++ [Decision.run input] <+: e → e <+: now ++ [Decision.run input] →
              e.length < (now ++ [Decision.run input]).length → publicAt l e →
              FreeEntryAt l Fclose.Hook.getln.pc (now ++ [Decision.run input]) e :=
            fun _ h1 _ hlt _ => (Nat.not_lt_of_ge h1.length_le hlt).elim
          exact .atNullFreeEntry run' shift' entNull closedAct relRoom hookNull live20 bp20
            nullArg retNull guardNull dfNull origNull hspInit openNull allPubNull
            (noReturn_of_noEntry closed0 hpreNext noEnt') (closed_of_noEntry closed0 hpreNext noEnt') timesNullStart
        | succ safe2 inst2 rest2 =>
          exact .toNullFree run' shift' (.succ safe2 inst2 rest2) (Nat.succ_pos _) entNull closedAct relRoom
            hookNull live20 bp20 nullArg retNull guardNull dfNull noEnt'
  | @atNullFreeEntry dsNull actual uNull midAct closeEv innerNull w20
      run shift entNull closedAct relRoom hookNull live20 bp20 nullArg retNull guardNull dfNull
      origNull rspNull openNull allPubNull noRetBefore closedBefore timesNullStart =>
    obtain ⟨entryNow, _⟩ := freeEntryAt_from_shifted inside.physical.1 inside.physical.2 ag run shift
      entNull retNull guardNull rspNull (by rw [hookNull.sp]; exact htopSlot)
    have notPop : ¬ poppedAt l dsNull now := by
      intro hpop
      have h1 := hpop.2
      rw [Epilogue.loadSaved (v := Fclose.Hook.getln.pc) origNull.word_] at h1
      have h2 : (Machine.ThreadContext.capture (atPrefix l now)).RIP = 0x406127 := entryNow.pc.rip
      rw [h2] at h1
      exact absurd h1 (by decide)
    have openNull' := openNull.step d notPop
    have allPubNull' := extend_allPub (d := d) allPubNull (fun _ => entryNow)
    rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
    · -- `free` b0 tail-jumps to `__libc_free` b0!
      obtain ⟨t0, t1, uEnd, outNull, kBody, ent0, ent1, step0, stepsBody, retBody, _,
        retNullO, storeNullO, dfOutNull⟩ := freeNullBodyNonHeap retNull nullArg
      have hEqU : uNull = t0.withStack (t0.stack ++ [Fclose.frame 21 Fclose.Hook.getln.pc]) := by
        have h1 : Thread.enterFn image "free" innerNull.args innerNull.mem [Fclose.frame 21 Fclose.Hook.getln.pc] =
            some (t0.withStack (t0.stack ++ [Fclose.frame 21 Fclose.Hook.getln.pc])) := by
          rw [Thread.enterFn_stack (stack := []) [Fclose.frame 21 Fclose.Hook.getln.pc], ent0,
            Thread.enterFn_stack_eq ent0]; rfl
        exact Option.some.inj (entNull.symm.trans h1)
      have hEq1 : (uNull.withStack (uNull.stack ++ outer)).step image =
          .next (t1.withStack (t1.stack ++ (Fclose.frame 21 Fclose.Hook.getln.pc :: outer))) := by
        rw [hEqU]
        have hstk : (t0.withStack (t0.stack ++ [Fclose.frame 21 Fclose.Hook.getln.pc])).withStack
            ((t0.withStack (t0.stack ++ [Fclose.frame 21 Fclose.Hook.getln.pc])).stack ++ outer) =
            t0.withStack (t0.stack ++ (Fclose.frame 21 Fclose.Hook.getln.pc :: outer)) := by
          cases t0; simp [Thread.withStack, List.append_assoc]
        rw [hstk]
        exact Thread.step_append_next step0 (Fclose.frame 21 Fclose.Hook.getln.pc :: outer)
      have locSrc : ExpiryLocal code (uNull.withStack (uNull.stack ++ outer)).cursor.body := by
        have hloc := w.runningLocal inside run
        obtain ⟨_, _, rfl⟩ := shift; exact hloc
      obtain ⟨actual', hact, shift'⟩ := shift.next locSrc hEq1
      obtain ⟨z', hgo, run', _⟩ := instrs.run_step hact ag run input
      rw [go] at hgo; cases hgo
      have hlt : dsNull.length < (now ++ [Decision.run input]).length := by
        have hspan : dsNull <+: now := openNull.span
        have := hspan.length_le
        simp only [List.length_append, List.length_singleton]; omega
      exact .inNullFreeBody run' shift' stepsBody retBody closedAct relRoom hookNull live20 bp20
        retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
        hlt noRetBefore closedBefore timesNullStart
    · exact .atNullFreeEntry run shift entNull closedAct relRoom hookNull live20 bp20
        nullArg retNull guardNull dfNull origNull rspNull openNull' allPubNull'
        noRetBefore closedBefore timesNullStart
    · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
      exact .atNullFreeEntry run' shift' entNull closedAct relRoom hookNull live20 bp20
        nullArg retNull guardNull dfNull origNull rspNull openNull' allPubNull'
        noRetBefore closedBefore timesNullStart
  | @inNullFreeBody dsNull k srcBare actual uEndBare outNull midAct closeEv innerNull w20
      run shift steps ret closedAct relRoom hookNull live20 bp20 retNull guardNull dfNull
      retNullO storeNullO dfOutNull origNull rspNull openNull allPubNull dsNullLt
      noRetBefore closedBefore timesNullStart =>
    have hfnAct : actual.fn = "__libc_free" := by
      have h0 := steps.fn; obtain ⟨_, _, rfl⟩ := shift; exact h0
    have notPub : ¬ publicAt l now :=
      notPublic_of_user w inside run ⟨by rw [hfnAct]; decide, by rw [hfnAct]; decide⟩
    have notPop : ¬ poppedAt l dsNull now := by
      intro hpop
      have h1 := hpop.2
      rw [Epilogue.loadSaved (v := Fclose.Hook.getln.pc) origNull.word_] at h1
      change (atPrefix l now).RIP = Fclose.Hook.getln.pc at h1
      have hrip : (atPrefix l now).RIP = x.machine.RIP := congrArg (fun s : KernelState => s.RIP) inside.physical.2
      rw [hrip] at h1
      exact libcFreeRip_ne_getln ag run hfnAct h1
    have openNull' := openNull.step d notPop
    have allPubNull' := extend_allPub (d := d) allPubNull (fun h => (notPub h).elim)
    have hlt' : dsNull.length < (now ++ [d]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    cases steps with
    | zero _ hfn =>
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · -- `__libc_free` b38 executes RET back to `fclose` b21!
        obtain ⟨kNullRet, nullTimers, retNullAct⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        let outNullAct : Fclose.Out := { outNull with store := kNullRet }
        have acc : Frame.accepts (some ⟨64, Fclose.Hook.getln.pc⟩) outNullAct.tag = true := by
          change Frame.accepts (some ⟨64, Fclose.Hook.getln.pc⟩) outNull.tag = true
          rw [retNullO.1, guardNull]; decide
        have hretStep : Thread.ret image (Fclose.frame 21 Fclose.Hook.getln.pc :: outer) outNullAct =
            .next (Fclose.block 21 Fn.fclose.b21 outNull.values kNullRet outer) := by
          rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]; rfl
        obtain ⟨z', hgo, run21, agY⟩ := instrs.run_step (retNullAct.step.trans hretStep) ag run input
        rw [go] at hgo; cases hgo
        have exEnd := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
        obtain ⟨atEndPC, rspEnd, storeEnd⟩ := fcloseResumeAtRet (b := 21) (body := Fn.fclose.b21)
          (pcExpected := Fclose.Hook.getln.pc) (by decide)
          (by change (4, 4) ∈ entryMap (Fn.fclose.live 21); decide +kernel)
          agY run21 exEnd.1 exEnd.2
        have popNull : poppedAt l dsNull (now ++ [.run input]) := by
          refine ⟨rspEnd.trans (retNullO.2.1.trans (congrArg (· + 8) rspNull.symm)), ?_⟩
          rw [atEndPC.rip, Epilogue.loadSaved (v := Fclose.Hook.getln.pc) origNull.word_]
        have retCallNull : ReturnedCall l dsNull (now ++ [.run input]) none :=
          openNull'.close hlt' exEnd.1 atEndPC popNull
        have closedNullRet : heapCallsClosed l (now ++ [.run input]) :=
          heapCallsClosed_of_free closedBefore openNull'.span origNull popNull allPubNull'
        have timesNullRet : TimersExpired innerNull.mem (atPrefix l (now ++ [Decision.run input])).external := by
          change TimersExpired innerNull.mem (Ladder.trace P l.initial (now ++ [Decision.run input])).state.external
          rw [exEnd.2, ← storeEnd, ← storeNullO]; exact nullTimers
        let nr : NullFreeReceipts l ds a := {
          dsNull := dsNull, dsNullRet := now ++ [.run input], midAct := midAct, closeEv := closeEv,
          closedAct := closedAct, room := relRoom, innerNull := innerNull, outNull := outNull, w20 := w20,
          hookNull := hookNull, live20 := live20, bp20 := bp20, dfNull := dfNull, retNullO := retNullO,
          dfOutNull := dfOutNull, noRetBefore := noRetBefore, retCallNull := retCallNull,
          closedNullRet := closedNullRet, timesNullStart := timesNullStart, timesNullRet := timesNullRet
        }
        -- Dispatch `.file` from `fclose` b21 → `free(fp)` b0!
        have live21 := (hookNull.back live20 retNullO).1
        obtain ⟨innerFileNom, callF, hookFile⟩ := Fclose.dispatch .file live21 relRoom.free (fun e => nomatch e) []
        obtain ⟨uFile, entFile⟩ : ∃ uFile,
            Thread.enterFn image "free" innerFileNom.args innerFileNom.mem [Fclose.frame 22 Fclose.Hook.file.pc] = some uFile := by
          rw [Thread.enterFn_of_func freeLookup]; exact ⟨_, rfl⟩
        change (Fclose.block 21 Fn.fclose.b21 outNull.values
          (Fclose.dropped a.caller midAct.store a.previous a.next a.head) []).blockStep image =
          .ofOption (Thread.enterFn image "free" innerFileNom.args innerFileNom.mem
            [Fclose.frame 22 Fclose.Hook.file.pc]) at callF
        rw [entFile] at callF
        obtain ⟨kF, hkFpos, nhsF⟩ := nonHeapSteps_of_blockStep fcloseBlockSafe Fclose.lookup callF
        have hdropEq : Fclose.dropped a.caller midAct.store a.previous a.next a.head = innerNull.mem :=
          hookNull.store.symm
        have hsrc21 : Thread.enter image "fclose" 21 outNull.values
            (Fclose.dropped a.caller midAct.store a.previous a.next a.head) [] =
            some (Fclose.block 21 Fn.fclose.b21 outNull.values
              (Fclose.dropped a.caller midAct.store a.previous a.next a.head) []) := by
          rw [Thread.enter_of_func Fclose.lookup]; rfl
        have dfFile : innerFileNom.args[22] = a.caller.args[22] :=
          (Musl.Stdio.Direction.enterFnDF entFile
            (Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, nhsF.toStepsN⟩
              (show Musl.Stdio.Direction.Start outNull.values[22]
                (Fclose.block 21 Fn.fclose.b21 outNull.values
                  (Fclose.dropped a.caller midAct.store a.previous a.next a.head) []) from
                ⟨_, _, _, _, [], by decide, trivial, rfl, hsrc21⟩).running)).trans
            (dfOutNull.trans dfNull)
        have shift21 : Shifted
            ((Fclose.block 21 Fn.fclose.b21 outNull.values (Fclose.dropped a.caller midAct.store a.previous a.next a.head) []).withStack
              ((Fclose.block 21 Fn.fclose.b21 outNull.values (Fclose.dropped a.caller midAct.store a.previous a.next a.head) []).stack ++ outer))
            (Fclose.block 21 Fn.fclose.b21 outNull.values kNullRet outer) :=
          ⟨kNullRet, by rw [hdropEq, ← storeNullO]; exact nullTimers, rfl⟩
        have emptyNoEnt : OrdinaryTravel.NoEntry l nr.dsNullRet (now ++ [.run input]) :=
          fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim
        exact .toFileFree nr run21 shift21 nhsF hkFpos entFile hookFile dfFile (List.prefix_refl _) emptyNoEnt
      · exact .inNullFreeBody run shift (.zero _ hfn) ret closedAct relRoom hookNull live20 bp20
          retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
          hlt' noRetBefore closedBefore timesNullStart
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .inNullFreeBody run' shift' (.zero _ hfn) ret closedAct relRoom hookNull live20 bp20
          retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
          hlt' noRetBefore closedBefore timesNullStart
    | succ hfn inst rest =>
      have instOut := Thread.step_append_next inst (Fclose.frame 21 Fclose.Hook.getln.pc :: outer)
      have hcases := step_inSym_succ w inside run shift hfn (by decide) instOut go
      rcases hcases.2 with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .inNullFreeBody run' shift' (.succ hfn inst rest) ret closedAct relRoom hookNull live20 bp20
          retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
          hlt' noRetBefore closedBefore timesNullStart
      · exact .inNullFreeBody run' shift' (.succ hfn inst rest) ret closedAct relRoom hookNull live20 bp20
          retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
          hlt' noRetBefore closedBefore timesNullStart
      · exact .inNullFreeBody run' shift' rest ret closedAct relRoom hookNull live20 bp20
          retNull guardNull dfNull retNullO storeNullO dfOutNull origNull rspNull openNull' allPubNull'
          hlt' noRetBefore closedBefore timesNullStart
  | @toFileFree k srcBare actual uFile innerFileNom nr run shift steps hkPos entFile hookFile dfFile dsNullRetPre noEnt =>
    cases steps with
    | zero => omega
    | @succ k' _ uNext _ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have dsNullRetPre' := dsNullRetPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .toFileFree nr run' shift' (.succ safe inst rest) hkPos entFile hookFile dfFile dsNullRetPre' noEnt'
      · exact .toFileFree nr run' shift' (.succ safe inst rest) hkPos entFile hookFile dfFile dsNullRetPre' noEnt'
      · cases rest with
        | zero =>
          -- Arrived at `free(fp)` entry!
          have exNext := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
          have agY := ag.of_step instrs.runRule go
          have insideNext : AllocatorInterior l instrs ds start outer (now ++ [.run input]) y :=
            inside.step before go
          have onlyY := w.onlyTask insideNext
          have cfY := w.callFacts insideNext
          rw [Thread.enterFn_of_func freeLookup] at entFile; cases entFile
          obtain ⟨kF, timesF, hactEq⟩ := shift'
          have hstore : actual'.cursor.store = y.machine.external := (running_relation agY run').store
          have hkEq : kF = y.machine.external := by
            have : actual'.cursor.store = kF := by rw [hactEq]; rfl
            exact this.symm.trans hstore
          subst hkEq
          have entPhys : Thread.enterFn image "free" innerFileNom.args y.machine.external
              (Fclose.frame 22 Fclose.Hook.file.pc :: outer) = some actual' := by
            rw [Thread.enterFn_of_func freeLookup, hactEq]; rfl
          have hspF : Llama2c.word innerFileNom.args 4 = reg y.machine .rsp :=
            (freeEntryFacts entPhys agY run' exNext.1 exNext.2).2
          have floorF : 0x401100 ≤ (reg y.machine .rsp).toNat := by
            rw [← hspF]
            have hspEq : Llama2c.word innerFileNom.args 4 = a.caller.rsp - 32 := by
              change innerFileNom.rsp = _; rw [hookFile.sp]
              unfold Fclose.childSlot Fflush.childSlot StackWords.slot; dsimp; bv_omega
            rw [hspEq, spStart]
            have hge : (32 : BitVec 64).toNat ≤ (reg start.machine .rsp).toNat := by
              change 32 ≤ _; omega
            rw [BitVec.toNat_sub_of_le hge]
            change 0x401100 ≤ (reg start.machine .rsp).toNat - 32
            omega
          have hlive21 := (nr.hookNull.back nr.live20 nr.retNullO).1
          have hbp21 : Llama2c.word nr.outNull.values 5 = 0 :=
            (nr.hookNull.back nr.live20 nr.retNullO).2.trans nr.bp20
          obtain ⟨hpFile, footer, _⟩ := hready.heap l.tid nr.midAct [nr.closeEv] nr.closedAct
            innerFileNom nr.outNull.values hookFile hlive21 hbp21 dfFile
          have fPath0 : AllocatorInterior l instrs (now ++ [.run input]) y
              (Fclose.frame 22 Fclose.Hook.file.pc :: outer) (now ++ [.run input]) y :=
            .entryState exNext.1 exNext.2
          exact .inFileFree nr hookFile hpFile footer timesF entPhys agY run' onlyY floorF
            cfY.socketAbsent cfY.zombies (noReturn_of_noEntry nr.closedNullRet dsNullRetPre' noEnt')
            (closed_of_noEntry nr.closedNullRet dsNullRetPre' noEnt') fPath0 .start
        | succ safe2 inst2 rest2 =>
          exact .toFileFree nr run' shift' (.succ safe2 inst2 rest2) (Nat.succ_pos _)
            entFile hookFile dfFile dsNullRetPre' noEnt'
  | @inFileFree dsFree xFree actualFree innerFileNom rsF nr hookFile hpFile footer timesFree
      entPhys agF runF onlyF floorF sockF zombF noRetMid closedFree fPath fLog =>
    let fOuter := Fclose.frame 22 Fclose.Hook.file.pc :: outer
    let hc : HeapCall := { a.heap innerFileNom with call := { innerFileNom with mem := xFree.machine.external } }
    have preF : (freeSpec (FileHeap.rule l.tid)).pre hc innerFileNom.args xFree.machine.external :=
      ⟨heapPre_timers hpFile timesFree,
       .inr ⟨allocationBytes, by rw [hookFile.arg _ rfl]; exact hready.owned⟩,
       FileHeap.heapRule runF.current⟩
    by_cases hret : AllocatorRetDecision l fOuter x d
    · -- `free(fp)` executes its first matching RET back to `fclose` b22!
      obtain ⟨iF, uF, outFile, rfl, runEnd, retEnd⟩ := hret
      have postF := free_firstRetPost (FileHeap.rule l.tid) l dsFree xFree fOuter hc innerFileNom.args actualFree
        preF entPhys agF runF onlyF floorF sockF zombF fPath fLog runEnd retEnd
      obtain ⟨_, J', hpPhys, _, _⟩ := postF
      have freePost : HeapPost (a.heap innerFileNom) outFile J' Mallocng.freeScratch none :=
        heapPost_of_preTimers timesFree hpPhys
      have hlive21 := (nr.hookNull.back nr.live20 nr.retNullO).1
      have hbp21 : Llama2c.word nr.outNull.values 5 = 0 :=
        (nr.hookNull.back nr.live20 nr.retNullO).2.trans nr.bp20
      have guardFile : innerFileNom.ret = Fclose.Hook.file.pc := hookFile.guard nr.room.free
      have acc : Frame.accepts (some ⟨64, Fclose.Hook.file.pc⟩) outFile.tag = true := by
        rw [freePost.returns.1, guardFile]; decide
      have hretStep : Thread.ret image fOuter outFile =
          .next (Fclose.block 22 Fn.fclose.b22 outFile.values outFile.store outer) := by
        rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]; rfl
      obtain ⟨z', hgo, run22, agY⟩ := instrs.run_step (retEnd.step.trans hretStep) ag runEnd iF
      rw [go] at hgo; cases hgo
      have exEnd := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
      have ⟨exF, atF⟩ := interior_startPhysical fPath
      obtain ⟨atFPC, spF⟩ := freeEntryFacts entPhys agF runF exF atF
      have rspStart : reg (atPrefix l dsFree) .rsp = innerFileNom.rsp := atF ▸ spF.symm
      have smF := timers_sameMem timesFree
      have rdF : Readable (atPrefix l dsFree).external (reg (atPrefix l dsFree) .rsp) 8 := by
        rw [rspStart, atF]; exact smF.readable hpFile.ret.1
      have ldF : memLoad (atPrefix l dsFree).external (reg (atPrefix l dsFree) .rsp) 64 = Fclose.Hook.file.pc := by
        rw [rspStart, atF, smF.load]; exact guardFile
      have wordF : Composition.Word (atPrefix l dsFree) (reg (atPrefix l dsFree) .rsp) 8 Fclose.Hook.file.pc.toNat :=
        ProvableZdr.Llama2c.Main.BuildTokenizerSampler.wordOfLoad rdF (by decide) (by rw [rspStart, hookFile.sp]; exact htopSlot) ldF
      have origFree : FreeEntryAt l Fclose.Hook.file.pc dsFree dsFree := ⟨atFPC, rfl, wordF⟩
      have roomF : (reg (atPrefix l dsFree) .rsp).toNat + 8 < 2 ^ 64 := by
        have hlt := rdF.1; unfold Memory.userLimit at hlt; omega
      have boundF : AllocatorStackBound l instrs dsFree xFree fOuter :=
        free_stackBound (FileHeap.rule l.tid) l dsFree xFree fOuter hc innerFileNom.args actualFree
          preF entPhys agF runF onlyF floorF sockF zombF
      have pcsF : FreePCExclusion l dsFree xFree fOuter :=
        FreePCExclusion.ofInterior (free_interiorPC (FileHeap.rule l.tid) l dsFree xFree fOuter hc innerFileNom.args actualFree
          preF entPhys agF runF onlyF floorF sockF zombF)
      have wrapF : WrapperIdentity 0x406127 l dsFree xFree fOuter :=
        free_wrapperIdentity (FileHeap.rule l.tid) l dsFree xFree fOuter hc innerFileNom.args actualFree
          preF entPhys agF runF onlyF floorF sockF zombF
      have flogF := FreeLog.ofInterior origFree boundF roomF
        (fun fIn pub => FreeEntryAt.ofWrapper origFree pcsF wrapF fIn pub) fPath
      obtain ⟨atEndPC, rspEnd, storeEnd⟩ := fcloseResumeAtRet (b := 22) (body := Fn.fclose.b22)
        (pcExpected := Fclose.Hook.file.pc) (by decide)
        (by change (4, 4) ∈ entryMap (Fn.fclose.live 22); decide +kernel)
        agY run22 exEnd.1 exEnd.2
      have poppedF : poppedAt l dsFree (now ++ [.run iF]) := by
        refine ⟨rspEnd.trans (freePost.returns.2.1.trans (congrArg (· + 8) rspStart.symm)), ?_⟩
        rw [atEndPC.rip, Epilogue.loadSaved (v := Fclose.Hook.file.pc) origFree.word_]
      have openF' := flogF.first_.step (.run iF) (freeBeforePop boundF roomF fPath)
      have hltF : dsFree.length < (now ++ [Decision.run iF]).length := by
        have := (Walked.prefix_of_interior fPath).length_le
        simp only [List.length_append, List.length_singleton]; omega
      have retCallFile : ReturnedCall l dsFree (now ++ [.run iF]) none :=
        openF'.close hltF exEnd.1 atEndPC poppedF
      have closedFreeRet : heapCallsClosed l (now ++ [.run iF]) := by
        refine heapCallsClosed_of_free closedFree openF'.span origFree poppedF ?_
        intro e h1 h2 hlt hpub
        have hle : e <+: now := List.prefix_of_prefix_length_le h2 ⟨[.run iF], rfl⟩ (by
          simp only [List.length_append, List.length_singleton] at hlt; omega)
        obtain ⟨zE, fPathE⟩ := allocatorInterior_prefix fPath h1 hle
        exact FreeEntryAt.ofWrapper origFree pcsF wrapF fPathE hpub
      obtain ⟨outFinal, kAfter, uEndBare, nhsAfter, retAfter, hfnEnd, _, _, storeFinal, _⟩ :=
        fcloseAfterFreeNonHeap footer hpFile.inv hookFile hlive21 freePost
      let R : FileFreeReceipts l ds a := {
        nr := nr, dsFree := dsFree, dsFreeRet := now ++ [.run iF], J' := J',
        innerFileNom := innerFileNom, outFile := outFile, hookFile := hookFile,
        hpFile := hpFile, freePost := freePost, noRetMid := noRetMid,
        retCallFile := retCallFile, closedFreeRet := closedFreeRet,
        timesFreeStart := atF ▸ timesFree, storeFreeRet := storeEnd.trans (congrArg (fun s : KernelState => s.external) exEnd.2.symm)
      }
      have emptyNoEnt : OrdinaryTravel.NoEntry l R.dsFreeRet (now ++ [.run iF]) :=
        fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim
      have run22' : Running y l.tid ((Fclose.block 22 Fn.fclose.b22 outFile.values outFile.store []).withStack
          ((Fclose.block 22 Fn.fclose.b22 outFile.values outFile.store []).stack ++ outer)) := run22
      exact .afterFileFree R run22' (.start _) nhsAfter retAfter hfnEnd storeFinal (List.prefix_refl _) emptyNoEnt
    · -- Still inside `free(fp)`
      have fPath' := fPath.step hret go
      have fLog' := fLog.step d
      rw [inside.physical.2] at fLog'
      rw [← replyAfter_cons]
      exact .inFileFree nr hookFile hpFile footer timesFree entPhys agF runF onlyF floorF
        sockF zombF noRetMid closedFree fPath' fLog'
  | @afterFileFree k srcBare actual uEndBare outFinal rsF R
      run shift steps ret hfnEnd storeFinal dsFreeRetPre noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by
        obtain ⟨_, _, rfl⟩ := shift
        change srcBare.fn ≠ "malloc" ∧ srcBare.fn ≠ "free"
        rw [hfnEnd]; decide)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have dsFreeRetPre' := dsFreeRetPre.trans (List.prefix_append _ [d])
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨_, _, retAct⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        exact (before ⟨input, _, _, rfl, run, retAct⟩).elim
      · exact .afterFileFree R run shift (.zero _) ret hfnEnd storeFinal dsFreeRetPre' noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .afterFileFree R run' shift' (.zero _) ret hfnEnd storeFinal dsFreeRetPre' noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have dsFreeRetPre' := dsFreeRetPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .afterFileFree R run' shift' (.succ safe inst rest) ret hfnEnd storeFinal dsFreeRetPre' noEnt'
      · exact .afterFileFree R run' shift' (.succ safe inst rest) ret hfnEnd storeFinal dsFreeRetPre' noEnt'
      · exact .afterFileFree R run' shift' rest ret hfnEnd storeFinal dsFreeRetPre' noEnt'

private theorem fcloseStage_of_interior {l ds start outer a t0}
    (w : Walked fcloseClosure l ds start outer)
    (hready : Fclose.Timer.Ready a)
    (closed0 : heapCallsClosed l ds)
    (enter : Thread.enterFn image "fclose" a.caller.args a.caller.mem outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (memEq : a.caller.mem = start.machine.external)
    (floor : 0x401100 + 32 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit) :
    ∀ {now x rs}, AllocatorInterior l instrs ds start outer now x →
      NativeReplies l ds now rs → FcloseStage l ds start outer a now x rs := by
  have spStart : a.caller.rsp = reg start.machine .rsp :=
    fcloseEntrySp (memEq ▸ enter) ag0 run0
  intro now x rs inside
  induction inside generalizing rs with
  | entryState _ _ =>
    intro log
    obtain rfl := nativeReplies_start_eq log
    obtain ⟨tBare, f, cb, wReq, k0, entBare, nhs0, flush, close, bp, dfCb, nr, arg, sp, abi, dfReq⟩ :=
      fcloseStartNonHeap hready
    have hEq0 : t0 = tBare.withStack (tBare.stack ++ outer) := by
      have h1 : Thread.enterFn image "fclose" a.caller.args a.caller.mem outer =
          some (tBare.withStack (tBare.stack ++ outer)) := by
        rw [Thread.enterFn_stack (stack := []) outer, entBare, Thread.enterFn_stack_eq entBare]; rfl
      exact Option.some.inj (enter.symm.trans h1)
    have run0' : Running start l.tid (tBare.withStack (tBare.stack ++ outer)) := hEq0 ▸ run0
    have emptyNoEnt : OrdinaryTravel.NoEntry l ds ds :=
      fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim
    exact .toClose run0' (.start _) nhs0 flush close bp dfCb nr arg sp abi dfReq emptyNoEnt
  | @step prev y z d prior before go ih =>
    intro log
    obtain ⟨rs0, log0, rfl⟩ := nativeReplies_step_inv (Walked.prefix_of_interior prior) log
    rw [prior.physical.2]
    exact (ih log0).step w prior hready closed0 spStart floor top before go

private theorem fclose_at_ret {l ds start outer a t0 q z u out rs}
    (w : Walked fcloseClosure l ds start outer)
    (hready : Fclose.Timer.Ready a)
    (closed0 : heapCallsClosed l ds)
    (enter : Thread.enterFn image "fclose" a.caller.args a.caller.mem outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (memEq : a.caller.mem = start.machine.external)
    (floor : 0x401100 + 32 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (run : Running z l.tid u) (ret : ReturnThread image outer out u) :
    ∃ (R : FileFreeReceipts l ds a) (uEndBare : Thread KernelData) (outFinal : Fclose.Out),
      Shifted (uEndBare.withStack (uEndBare.stack ++ outer)) u ∧
      ReturnThread image [] outFinal uEndBare ∧
      uEndBare.fn = "fclose" ∧
      outFinal.store = R.outFile.store ∧
      R.dsFreeRet <+: ds ++ q ∧
      OrdinaryTravel.NoEntry l R.dsFreeRet (ds ++ q) := by
  have st := fcloseStage_of_interior w hready closed0 enter ag0 run0 memEq floor top inside log
  have locAct := w.runningLocal inside run
  cases st with
  | toClose runS shift steps _ _ _ _ _ _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    cases steps with
    | zero =>
      obtain ⟨kAct, _, rfl⟩ := shift
      exact (not_returnThread_of_kernel (closeBlock2Step _ kAct _) ret).elim
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locAct inst shift ret).elim
  | pendingClose call _ _ _ _ _ _ _ _ _ _ =>
    cases call.pending.position.symm.trans run.position
  | closeTail runS shift _ _ _ _ _ _ _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    obtain ⟨_, _, rfl⟩ := shift
    obtain ⟨_, _, _, hstk, _⟩ := ret
    have hlen := congrArg List.length hstk
    simp only [Thread.withStore, Thread.withStack, List.length_append, List.length_cons] at hlen
    omega
  | toNullFree runS shift steps hkPos _ _ _ _ _ _ _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    cases steps with
    | zero => omega
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locAct inst shift ret).elim
  | atNullFreeEntry runS shift entNull _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    rw [Thread.enterFn_of_func freeLookup] at entNull; cases entNull
    obtain ⟨_, _, rfl⟩ := shift
    obtain ⟨_, _, _, hstk, _⟩ := ret
    have hlen := congrArg List.length hstk
    simp only [Thread.withStore, Thread.withStack, List.length_append, List.length_cons] at hlen
    omega
  | inNullFreeBody runS shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    obtain ⟨_, _, rfl⟩ := shift
    obtain ⟨_, _, _, hstk, _⟩ := ret
    have hlen := congrArg List.length hstk
    simp only [Thread.withStore, Thread.withStack, List.length_append, List.length_cons] at hlen
    omega
  | toFileFree _ runS shift steps hkPos _ _ _ _ _ =>
    cases runS.position.symm.trans run.position
    cases steps with
    | zero => omega
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locAct inst shift ret).elim
  | @inFileFree dsFree xFree actualFree innerFileNom rsF nr hookFile hpFile footer timesFree
      entPhys agF runF onlyF floorF sockF zombF _ _ fPath _ =>
    let fOuter := Fclose.frame 22 Fclose.Hook.file.pc :: outer
    let hc : HeapCall := { a.heap innerFileNom with call := { innerFileNom with mem := xFree.machine.external } }
    have preF : (freeSpec (FileHeap.rule l.tid)).pre hc innerFileNom.args xFree.machine.external :=
      ⟨heapPre_timers hpFile timesFree,
       .inr ⟨allocationBytes, by rw [hookFile.arg _ rfl]; exact hready.owned⟩,
       FileHeap.heapRule runF.current⟩
    have fLoc := (free_interiorPC (FileHeap.rule l.tid) l dsFree xFree fOuter hc innerFileNom.args actualFree
      preF entPhys agF runF onlyF floorF sockF zombF fPath).1
    cases fLoc with
    | user runF' insideF =>
      cases runF'.position.symm.trans run.position
      have hle := callers_length_le insideF.callers
      obtain ⟨_, _, _, hstk, _⟩ := ret
      rw [hstk] at hle
      simp only [fOuter, List.length_cons] at hle
      omega
    | pending pos _ _ _ => cases pos.symm.trans run.position
  | afterFileFree R runS shift steps retEnd hfnEnd storeFinal dsFreeRetPre noEnt =>
    cases runS.position.symm.trans run.position
    cases steps with
    | zero => exact ⟨R, _, _, shift, retEnd, hfnEnd, storeFinal, dsFreeRetPre, noEnt⟩
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locAct inst shift ret).elim

/-- `CallObligations.retOutside` for `fclose`: at `fclose`'s first matching outer RET,
    every earlier public heap entry (including both internal `free` calls) is already closed
    and the RET itself is not a public heap entry. -/
theorem fclose_retOutside {l ds start outer a t0 p z u out}
    (w : Walked fcloseClosure l ds start outer)
    (hready : Fclose.Timer.Ready a)
    (outside0 : OrdinaryTravel.OutsideHeap l ds)
    (enter : Thread.enterFn image "fclose" a.caller.args a.caller.mem outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (memEq : a.caller.mem = start.machine.external)
    (floor : 0x401100 + 32 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ p) z)
    (run : Running z l.tid u) (ret : ReturnThread image outer out u) :
    OrdinaryTravel.OutsideHeap l (ds ++ p) ∧ ¬ OrdinaryTravel.HeapEntry l (ds ++ p) := by
  have closed0 : heapCallsClosed l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    outside0 e sub lt ⟨pc, n, at_, req⟩
  obtain ⟨rs, log⟩ := nativeReplies_exists l ds p
  obtain ⟨R, uEndBare, _, shift, _, hfnEnd, _, dsFreeRetPre, noEnt⟩ :=
    fclose_at_ret w hready closed0 enter ag0 run0 memEq floor top inside log run ret
  have closedHere := closed_of_noEntry R.closedFreeRet dsFreeRetPre noEnt
  have notPub := notPublic_of_user w inside run (by
    obtain ⟨_, _, rfl⟩ := shift
    change uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free"
    rw [hfnEnd]; decide)
  exact ⟨fun e sub lt ⟨pc, n, at_, req⟩ => closedHere e sub lt ⟨pc, n, at_, req⟩,
    fun ⟨pc, n, at_, req⟩ => notPub ⟨pc, n, at_, req⟩⟩

/-- Physical walk outcome at `fclose`'s first matching outer RET `finish = (ds ++ q) ++ [.run i]`. -/
theorem fcloseWalkOutcome {l ds start outer a t0 q z u out i y}
    (w : Walked fcloseClosure l ds start outer)
    (hready : Fclose.Timer.Ready a)
    (outside0 : OrdinaryTravel.OutsideHeap l ds)
    (enter : Thread.enterFn image "fclose" a.caller.args a.caller.mem outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (memEq : a.caller.mem = start.machine.external)
    (floor : 0x401100 + 32 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ q) z)
    (run : Running z l.tid u) (ret : ReturnThread image outer out u)
    (_go : (linuxUserVM image instrs.knows).step z (.run i) = .next y []) :
    ∃ J', FcloseWalkOutcome l ds ((ds ++ q) ++ [.run i]) a out J' := by
  have closed0 : heapCallsClosed l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    outside0 e sub lt ⟨pc, n, at_, req⟩
  obtain ⟨rs, log⟩ := nativeReplies_exists l ds q
  obtain ⟨R, uEndBare, outFinal, shift, retEnd, hfnEnd, storeFinal, dsFreeRetPre, noEnt⟩ :=
    fclose_at_ret w hready closed0 enter ag0 run0 memEq floor top inside log run ret
  obtain ⟨kEnd, timesEnd, retShifted⟩ := shifted_returnedStore (w.runningLocal inside run) shift retEnd
  have hEqOut : out = { outFinal with store := kEnd } := returnThread_unique ret retShifted
  have htimes : TimersExpired R.outFile.store out.store := by
    rw [hEqOut, ← storeFinal]; exact timesEnd
  have notPub := notPublic_of_user w inside run (by
    obtain ⟨_, _, rfl⟩ := shift
    change uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free"
    rw [hfnEnd]; decide)
  have noEntEnd := noEntry_step (d := .run i) noEnt notPub
  have preEnd := dsFreeRetPre.trans (List.prefix_append _ [.run i])
  refine ⟨R.J', R.nr.dsNull, R.nr.dsNullRet, R.dsFree, R.dsFreeRet, R.nr.innerNull,
    R.innerFileNom, R.outFile, ?_, R.hpFile, R.freePost,
    R.nr.noRetBefore, R.nr.retCallNull, R.noRetMid, R.retCallFile,
    noReturn_of_noEntry R.closedFreeRet preEnd noEntEnd,
    R.nr.timesNullStart, R.nr.timesNullRet, R.timesFreeStart, R.storeFreeRet, htimes,
    closed_of_noEntry R.closedFreeRet preEnd noEntEnd⟩
  rw [R.hookFile.store]
  unfold Fclose.dropped
  rw [← R.nr.hookNull.store]

private theorem keptBytes_symm {m₀ m : KernelData} {ws : List Range}
    (h : KeptBytes m₀ m ws) : KeptBytes m m₀ ws := by
  obtain ⟨b, heq⟩ := h.eq
  have hsp : Memory.space m = Memory.space m₀ := h.space
  refine ⟨⟨m₀.backing, by rw [heq]⟩, fun a hlt hap => ?_, h.nextPage.symm, fun p o ho hloc => ?_⟩
  · exact (h.bytes a hlt (fun w hw => Apart.of_space' hsp.symm (hap w hw))).symm
  · exact (h.cells p o ho (fun w hw j hj => by rw [← hsp]; exact hloc w hw j hj)).symm

/-- Discharge `HeapAt l finish J'` and `BudgetAt l .weights J'` from `FcloseWalkOutcome`. -/
theorem fcloseWalkReceipts {l ds finish a out J'}
    (walk : FcloseWalkOutcome l ds finish a out J')
    (before : HeapAt l ds a.H)
    (budget : BudgetAt l .weights a.H)
    (env : a.E = heapEnv l)
    (slotHigh : 0x419000 ≤ (Fclose.childSlot a.caller).toNat)
    (slotLow : (Fclose.childSlot a.caller).toNat + 8 ≤ Memory.userLimit)
    (slotForeign : FileHeap.Foreign (heapEnv l) (Fclose.childSlot a.caller) 8)
    (storeOut : out.store = (atPrefix l finish).external) :
    HeapAt l finish J' ∧ BudgetAt l .weights J' := by
  obtain ⟨dsNull, dsNullRet, dsFree, dsFreeRet, innerNull, innerFileNom, outFile,
    memEq, hpFile, freePost, noRet1, retNull, noRet2, retFile, noRet3,
    timesNullStart, timesNullRet, timesFreeStart, storeFreeRet, timesEnd, _⟩ := walk
  have invFileNom : HeapInv (heapEnv l) innerFileNom.mem a.H := env ▸ hpFile.inv
  have invNull : HeapInv (heapEnv l) innerNull.mem a.H := by
    have keptFwd : KeptBytes innerNull.mem innerFileNom.mem [(Fclose.childSlot a.caller, 8)] := by
      rw [memEq]; exact KeptBytes.store _ _ _
    have keptRev := keptBytes_symm keptFwd
    have apartSlot : ∀ r ∈ a.H.regions, NumDisjoint r.range (Fclose.childSlot a.caller, 8) := by
      intro r hr
      obtain ⟨fr, hfr, hlo, hhi⟩ := slotForeign
      have sep := invFileNom.1.regionsForeign r hr fr hfr
      change r.base.toNat + r.len ≤ fr.1.toNat ∨ fr.1.toNat + fr.2 ≤ r.base.toNat at sep
      change r.base.toNat + r.len ≤ (Fclose.childSlot a.caller).toNat ∨
        (Fclose.childSlot a.caller).toNat + 8 ≤ r.base.toNat
      omega
    exact (Calls.HeapStatics.preserve invFileNom hpFile.sys hpFile.inj keptRev (by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨slotLow, .inl ⟨slotHigh, apartSlot⟩⟩)).1
  have invNullStart : HeapInv (heapEnv l) (atPrefix l dsNull).external a.H :=
    (timers_sameMem timesNullStart).heapInv invNull
  have invNullRet : HeapInv (heapEnv l) (atPrefix l dsNullRet).external a.H :=
    (timers_sameMem timesNullRet).heapInv invNull
  have invFreeStart : HeapInv (heapEnv l) (atPrefix l dsFree).external a.H :=
    (timers_sameMem timesFreeStart).heapInv invFileNom
  have invFreeRet : HeapInv (heapEnv l) (atPrefix l dsFreeRet).external J' := by
    rw [← storeFreeRet]; exact env ▸ freePost.inv
  have invEnd : HeapInv (heapEnv l) (atPrefix l finish).external J' := by
    rw [← storeOut]; exact (timers_sameMem timesEnd).heapInv (env ▸ freePost.inv)
  obtain ⟨fixed, k, hist0⟩ := before.history
  obtain ⟨t1, ht1, nr1⟩ := noRet1
  obtain ⟨t2, ht2, nr2⟩ := noRet2
  obtain ⟨t3, ht3, nr3⟩ := noRet3
  have histNullStart : Receipts l dsNull a.H fixed k := ht1 ▸ hist0.travel t1 nr1
  have histNullRet : Receipts l dsNullRet a.H fixed k :=
    histNullStart.free retNull invNullStart invNullRet rfl
  have histFreeStart : Receipts l dsFree a.H fixed k := ht2 ▸ histNullRet.travel t2 nr2
  have histFreeRet : Receipts l dsFreeRet J' fixed k :=
    histFreeStart.free retFile invFreeStart invFreeRet freePost.charge
  have histEnd : Receipts l finish J' fixed k := ht3 ▸ histFreeRet.travel t3 nr3
  refine ⟨⟨invEnd, freePost.dataBase.trans before.base, fixed, k, histEnd⟩, ?_⟩
  exact Budget.Ordinary.free budget freePost.charge

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior
