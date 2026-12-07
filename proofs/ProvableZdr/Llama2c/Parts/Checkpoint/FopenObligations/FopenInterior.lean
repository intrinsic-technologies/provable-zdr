import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Llama2c.Musl.Stdio.FdopenRetained
import ProvableZdr.Llama2c.MapWeights.PhysicalPop
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableReceipts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileSites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterMalloc
import ProvableZdr.Mallocng.ScratchDepth.MallocContract

/-! Physical 3-phase receipt discharge for `fopen`, driven from `fopenWalked`,
the linked allocator contracts (`Malloc.Public.malloc_satisfies`,
`malloc_rankedReturn`, `malloc_stackBound`, `MallocReach`), and the existing
public receipt lemmas (`mapperReturnReceipt`, `physicalMapperPop`,
`tableWalkReceipts`).

An execution of `fopen` from entry `ds` to its first matching RET
`finish = (ds ++ q) ++ [.run i]` passes through three disjoint phases:

1. **Before `malloc` (`fopen` b0..b4 → `SYS_open` → either `denied` RET or
   `__fdopen` b0..b2 → `malloc(1264)` entry `mStart`):**
   Every instruction executes in functions outside `{"malloc", "free"}`, so
   `fopenWalked`'s `fileUserPC` excludes all three public heap entry PCs
   (`0x40639d`, `0x406040`, `0x406127`). Hence `OrdinaryTravel.NoEntry` holds
   on `[ds, finish)` (on `denied`) or `[ds, mStart)` (on accepted open).
2. **Inside nested `malloc(1264)` (`mStart` → first `malloc` RET `mEnd`):**
   `malloc_rankedReturn`, `malloc_stackBound`, `MallocReach`,
   `mapperReturnReceipt`, `physicalMapperPop`, and `tableWalkReceipts` discharge
   `ReturnedCall l mStart mEnd (some 1264)`, `HeapInv` at `mStart` and `mEnd`,
   `MapperPops l ds mEnd [1264]`, `heapCallsClosed l mEnd`,
   `WalkReceipts l mEnd mStart mEnd`, and the concrete post-malloc `HeapState`
   `J'` with `HeapPost`.
3. **After `malloc` (`mEnd` at `__fdopen` b3..RET → `fopen` b11..RET, including
   cleanup `SYS_close` on NULL `malloc`):**
   Every instruction stays in the closed non-heap post-malloc block set
   `postWorld` (`__fdopen` blocks `≥ 3`, `fopen` blocks `≥ 11`, and their pure
   non-heap callees), giving `OrdinaryTravel.NoEntry l mEnd finish`,
   `NoReturn l mEnd turns2`, `MapperPops l ds finish [1264]`,
   `WalkReceipts l finish ds finish`, `heapCallsClosed l finish`, and
   `Llama2c.word out.values 0 = reg (atPrefix l mEnd) .rax`.
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenInterior

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth ScratchDepth.Interior
open Img Musl.Stdio Musl.Stdio.Interior Musl.Stdio.FopenFcloseHandoff Llama2c.Calls ProvableZdr.Llama2c.MapWeights Llama2c.ReadCheckpoint

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. Non-heap execution steps and closed non-heap sub-worlds -/

/-- A multi-step user execution where every executed instruction lies in a
    function other than `"malloc"` and `"free"`. -/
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

private theorem nonHeapSteps_of_blockStep_aux {F : Func KernelData} {u : Thread KernelData}
    (m : Nat) : ∀ {t : Thread KernelData},
      (F.counts t.label).length - t.index = m →
      t.fn ≠ "malloc" ∧ t.fn ≠ "free" →
      image.func t.fn = some F →
      t.blockStep image = .next u →
      ∃ k, 0 < k ∧ NonHeapSteps k t u := by
  induction m with
  | zero =>
    intro t hm safe hF hb
    have hnot : ¬ t.index + 1 < (F.counts t.label).length := by omega
    have hstep : t.step image = .next u := by
      rw [Thread.step_last hF hnot, ← Thread.blockStep_of_func hF, hb]
    exact ⟨1, by omega, .succ safe hstep (.zero u)⟩
  | succ m ih =>
    intro t hm safe hF hb
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hstep := Thread.step_inside hF hlt
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none =>
        rw [Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv] at hb
        exact nomatch hb
      | some c =>
        rw [hadv] at hstep
        let t' : Thread KernelData := { t with index := t.index + 1, cursor := c }
        have hb' : t'.blockStep image = .next u := by
          rw [Thread.blockStep_of_func (t := t') hF]
          rw [Thread.blockStep_of_func hF] at hb
          show Thread.transfer image t.fn t.label t.stack (c.finish (dialect image.code)) = .next u
          rw [Cursor.finish_of_advance hadv]
          exact hb
        obtain ⟨k, _, rest⟩ := ih (t := t') (by show (F.counts t.label).length - (t.index + 1) = m; omega) safe hF hb'
        exact ⟨k + 1, by omega, .succ safe hstep rest⟩
    · have hstep : t.step image = .next u := by
        rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF, hb]
      exact ⟨1, by omega, .succ safe hstep (.zero u)⟩

/-- Lift a single non-heap MapWeights.block step to `NonHeapSteps` (with positive step count). -/
theorem nonHeapSteps_of_blockStep {F : Func KernelData} {t u : Thread KernelData}
    (safe : t.fn ≠ "malloc" ∧ t.fn ≠ "free")
    (hF : image.func t.fn = some F)
    (hb : t.blockStep image = .next u) :
    ∃ k, 0 < k ∧ NonHeapSteps k t u :=
  nonHeapSteps_of_blockStep_aux _ rfl safe hF hb

/-! ### Generic closed-world checker for `NonHeapSteps` -/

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

private theorem bodyInWorld_advance {P : Sym → Nat → Bool} {f : Sym} {count : Nat}
    {cur u : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (hok : bodyInWorld P f cur.body = true)
    (hadv : cur.advance (dialect image.code) count = some u) :
    bodyInWorld P f u.body = true := by
  induction count generalizing cur with
  | zero => cases hadv; exact hok
  | succ n ih =>
    obtain ⟨v, body, m⟩ := cur
    cases body with
    | terminate term => cases hadv; exact hok
    | letOp op args next =>
      simp only [Cursor.advance, Block.advance] at hadv
      split at hadv
      · exact ih (cur := ⟨_, next, _⟩) hok hadv
      · contradiction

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
      | sys | trap | dyn | sigreturn => simp [bodyInWorld, edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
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
        | sys | trap | dyn | sigreturn => simp [edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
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
        | sys | trap | dyn | sigreturn => simp [edgeInWorld] at hok; try (simp [Edge.eval, Thread.transfer] at hnext)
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
        | sys | trap | dyn | sigreturn => simp [edgeInWorld] at heOk; try (simp [Edge.eval, Thread.transfer] at hnext)
    | call e c =>
      simp only [Block.eval, Terminator.eval] at hnext
      obtain ⟨tgt, args⟩ := e
      cases tgt with
      | sys | trap =>
        cases hct : c.target <;> simp [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
      | «local» k =>
        simp only [bodyInWorld, edgeInWorld, Bool.and_eq_true] at hok
        cases hct : c.target with
        | «local» retB =>
          rw [hct] at hok
          simp only [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
          cases hen : Thread.enter image f k _ m (.call f retB _ :: s) with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hok.1 (show WorldFrames P (.call f retB _ :: s) from ⟨hok.2, hfr⟩) hen
        | _ => simp [hct] at hok
      | fn g =>
        simp only [bodyInWorld, edgeInWorld, Bool.and_eq_true] at hok
        cases hct : c.target with
        | «local» retB =>
          rw [hct] at hok
          simp only [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
          cases hen : Thread.enterFn image g _ m (.call f retB _ :: s) with
          | none => rw [hen] at hnext; contradiction
          | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 hok.1 (show WorldFrames P (.call f retB _ :: s) from ⟨hok.2, hfr⟩) hen
        | _ => simp [hct] at hok
      | dyn | sigreturn => simp [bodyInWorld, edgeInWorld] at hok
    | switchCall c cs cf =>
      simp only [bodyInWorld, Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨hcsOk, hcfOk⟩ := hok
      cases hct : cf.target with
      | «local» retB =>
        rw [hct] at hcfOk
        simp only [Block.eval, Terminator.eval] at hnext
        cases hfind : List.lookup ((dialect (σ := KernelData) image.code).key v[c]) cs with
        | none => rw [hfind] at hnext; contradiction
        | some edge =>
          rw [hfind] at hnext
          obtain ⟨k', hm⟩ := mem_of_list_lookup hfind
          have heOk := hcsOk (k', edge) hm
          obtain ⟨tgt, args⟩ := edge
          cases tgt with
          | «local» k =>
            simp only [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
            cases hen : Thread.enter image f k _ m (.call f retB _ :: s) with
            | none => rw [hen] at hnext; contradiction
            | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed heOk (show WorldFrames P (.call f retB _ :: s) from ⟨hcfOk, hfr⟩) hen
          | fn g =>
            simp only [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
            cases hen : Thread.enterFn image g _ m (.call f retB _ :: s) with
            | none => rw [hen] at hnext; contradiction
            | some t' => rw [hen] at hnext; cases hnext; exact world_enterFn hclosed hEntry0 heOk (show WorldFrames P (.call f retB _ :: s) from ⟨hcfOk, hfr⟩) hen
          | sys | trap =>
            simp [Edge.eval, Cont.eval, Thread.transfer, hct] at hnext
          | dyn | sigreturn =>
            simp [edgeInWorld] at heOk
      | _ => simp [hct] at hcfOk
    | ret vs tag =>
      simp only [Block.eval, Terminator.eval, Thread.transfer] at hnext
      cases s with
      | nil => simp [Thread.ret] at hnext
      | cons fr rest =>
        cases fr with
        | call rf rb rguard =>
          rw [Thread.ret_call] at hnext
          split at hnext
          · cases hen : Thread.enter image rf rb _ m rest with
            | none => rw [hen] at hnext; contradiction
            | some t' => rw [hen] at hnext; cases hnext; exact world_enter hclosed hfr.1 hfr.2 hen
          · contradiction
        | restorer => exact hfr.elim
        | signal _ => exact hfr.elim

private theorem world_step {P : Sym → Nat → Bool} {t u : Thread KernelData}
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    (hok : WorldOk P t) (hst : t.step image = .next u) :
    WorldOk P u := by
  obtain ⟨hp, hfr, hbody⟩ := hok
  obtain ⟨F, hF⟩ := Thread.step_func hst (by simp)
  by_cases hlt : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hlt] at hst
    cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
    | none => rw [hadv] at hst; contradiction
    | some c =>
      rw [hadv] at hst; cases hst
      exact ⟨hp, hfr, bodyInWorld_advance hbody hadv⟩
  · rw [Thread.step_last hF hlt] at hst
    exact world_transfer hclosed hEntry0 hfr hbody hst

private theorem nonHeapSteps_of_stepsN_world {P : Sym → Nat → Bool}
    (hnoHeap : ∀ f b, P f b = true → f ≠ "malloc" ∧ f ≠ "free")
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    {k : Nat} {t u : Thread KernelData}
    (hsteps : StepsN image k t u) (hok : WorldOk P t) :
    NonHeapSteps k t u ∧ WorldOk P u := by
  induction hsteps with
  | zero t => exact ⟨.zero t, hok⟩
  | succ hst _ ih =>
    have hnext := world_step hclosed hEntry0 hok hst
    obtain ⟨rest, hu⟩ := ih hnext
    exact ⟨.succ (hnoHeap _ _ hok.1) hst rest, hu⟩

private theorem nonHeapSteps_of_execWithin_world {P : Sym → Nat → Bool}
    (hnoHeap : ∀ f b, P f b = true → f ≠ "malloc" ∧ f ≠ "free")
    (hclosed : ∀ {f e b body}, P f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld P f body = true)
    (hEntry0 : ∀ {g e}, P g 0 = true → image.entry g = some e → e.func.entry = 0)
    {B : Nat} {t : Thread KernelData} {o : CFG.Output Value KernelData Reg.count}
    (hex : ExecWithin image B t o) (hok : WorldOk P t) :
    ∃ k u, NonHeapSteps k t u ∧ ReturnThread image [] o u ∧ WorldOk P u := by
  obtain ⟨k, u, _, hs, hdone⟩ := hex
  obtain ⟨nhs, hu⟩ := nonHeapSteps_of_stepsN_world hnoHeap hclosed hEntry0 hs hok
  obtain ⟨F, hF⟩ := Thread.step_func hdone (by simp)
  by_cases hlt : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hF hlt] at hdone
    split at hdone <;> contradiction
  · rw [Thread.step_last hF hlt] at hdone
    obtain ⟨hst, hret⟩ := Thread.transfer_eq_done hdone
    exact ⟨k, u, nhs, ⟨F, hF, hlt, hst, hret⟩, hu⟩

/-! ### Three concrete closed non-heap sub-worlds (`by decide +kernel`) -/

private def reqWorld (f : Sym) (b : Nat) : Bool :=
  match f with
  | "fopen" => b == 0 || b == 1 || b == 2 || b == 3 || b == 4 || b == 12 || b == 13 || b == 14 || b == 15
  | "__fmodeflags" | "strchr" | "__strchrnul" | "strlen" | "__errno_location" => true
  | _ => false

private def helperWorld (f : Sym) (_ : Nat) : Bool :=
  match f with
  | "__syscall_ret" | "__errno_location" | "strchr" | "__strchrnul" | "strlen" => true
  | _ => false

private def postWorld (f : Sym) (b : Nat) : Bool :=
  match f with
  | "__fdopen" => decide (3 ≤ b)
  | "fopen" => decide (11 ≤ b)
  | "strchr" | "__strchrnul" | "strlen" | "__syscall_ret" | "__errno_location"
  | "memset" | "__ofl_lock" | "__ofl_add" | "__ofl_unlock" | "__lock" | "__unlock" => true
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

private theorem reqWorld_noHeap (f : Sym) (b : Nat) (h : reqWorld f b = true) :
    f ≠ "malloc" ∧ f ≠ "free" := by
  unfold reqWorld at h; split at h <;> simp_all

private theorem reqWorld_entry0 {g e} (hp : reqWorld g 0 = true) (he : image.entry g = some e) :
    e.func.entry = 0 := by
  unfold reqWorld at hp; split at hp <;> try contradiction
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "fopen" = some ⟨Fn.fopen.fn, place_fopen⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__fmodeflags" = some ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strchr" = some ⟨Fn.strchr.fn, place_strchr⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__strchrnul" = some ⟨Fn.__strchrnul.fn, place___strchrnul⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strlen" = some ⟨Fn.strlen.fn, place_strlen⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩)); rfl

private theorem reqWorld_closed :
    ∀ {f e b body}, reqWorld f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld reqWorld f body = true := by
  intro f e b body hp he hb
  unfold reqWorld at hp; split at hp
  · exact worldBlockCount_check reqWorld "fopen" (e₀ := ⟨Fn.fopen.fn, place_fopen⟩) (by rfl)
      (Fn.fopen.blocks_past place_fopen) (by decide +kernel) he b body (by simpa [reqWorld] using hp) hb
  · exact worldBlockCount_check reqWorld "__fmodeflags" (e₀ := ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩) (by rfl)
      (Fn.__fmodeflags.blocks_past place___fmodeflags) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check reqWorld "strchr" (e₀ := ⟨Fn.strchr.fn, place_strchr⟩) (by rfl)
      (Fn.strchr.blocks_past place_strchr) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check reqWorld "__strchrnul" (e₀ := ⟨Fn.__strchrnul.fn, place___strchrnul⟩) (by rfl)
      (Fn.__strchrnul.blocks_past place___strchrnul) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check reqWorld "strlen" (e₀ := ⟨Fn.strlen.fn, place_strlen⟩) (by rfl)
      (Fn.strlen.blocks_past place_strlen) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check reqWorld "__errno_location" (e₀ := ⟨Fn.__errno_location.fn, place___errno_location⟩) (by rfl)
      (Fn.__errno_location.blocks_past place___errno_location) (by decide +kernel) he b body rfl hb
  · contradiction

private theorem helperWorld_noHeap (f : Sym) (b : Nat) (h : helperWorld f b = true) :
    f ≠ "malloc" ∧ f ≠ "free" := by
  unfold helperWorld at h; split at h <;> simp_all

private theorem helperWorld_entry0 {g e} (hp : helperWorld g 0 = true) (he : image.entry g = some e) :
    e.func.entry = 0 := by
  unfold helperWorld at hp; split at hp <;> try contradiction
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strchr" = some ⟨Fn.strchr.fn, place_strchr⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__strchrnul" = some ⟨Fn.__strchrnul.fn, place___strchrnul⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strlen" = some ⟨Fn.strlen.fn, place_strlen⟩)); rfl

private theorem helperWorld_closed :
    ∀ {f e b body}, helperWorld f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld helperWorld f body = true := by
  intro f e b body hp he hb
  unfold helperWorld at hp; split at hp
  · exact worldBlockCount_check helperWorld "__syscall_ret" (e₀ := ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩) (by rfl)
      (Fn.__syscall_ret.blocks_past place___syscall_ret) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check helperWorld "__errno_location" (e₀ := ⟨Fn.__errno_location.fn, place___errno_location⟩) (by rfl)
      (Fn.__errno_location.blocks_past place___errno_location) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check helperWorld "strchr" (e₀ := ⟨Fn.strchr.fn, place_strchr⟩) (by rfl)
      (Fn.strchr.blocks_past place_strchr) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check helperWorld "__strchrnul" (e₀ := ⟨Fn.__strchrnul.fn, place___strchrnul⟩) (by rfl)
      (Fn.__strchrnul.blocks_past place___strchrnul) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check helperWorld "strlen" (e₀ := ⟨Fn.strlen.fn, place_strlen⟩) (by rfl)
      (Fn.strlen.blocks_past place_strlen) (by decide +kernel) he b body rfl hb
  · contradiction

private theorem postWorld_noHeap (f : Sym) (b : Nat) (h : postWorld f b = true) :
    f ≠ "malloc" ∧ f ≠ "free" := by
  unfold postWorld at h; split at h <;> simp_all

private theorem postWorld_entry0 {g e} (hp : postWorld g 0 = true) (he : image.entry g = some e) :
    e.func.entry = 0 := by
  unfold postWorld at hp; split at hp <;> try (simp at hp; done)
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strchr" = some ⟨Fn.strchr.fn, place_strchr⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__strchrnul" = some ⟨Fn.__strchrnul.fn, place___strchrnul⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "strlen" = some ⟨Fn.strlen.fn, place_strlen⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "memset" = some ⟨Fn.memset.fn, place_memset⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__ofl_lock" = some ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__ofl_add" = some ⟨Fn.__ofl_add.fn, place___ofl_add⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__ofl_unlock" = some ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__lock" = some ⟨Fn.__lock.fn, place___lock⟩)); rfl
  · cases Option.some.inj (he.symm.trans (rfl : image.entry "__unlock" = some ⟨Fn.__unlock.fn, place___unlock⟩)); rfl

private theorem postWorld_closed :
    ∀ {f e b body}, postWorld f b = true → image.entry f = some e →
      e.func.blocks b = some body → bodyInWorld postWorld f body = true := by
  intro f e b body hp he hb
  unfold postWorld at hp; split at hp
  · exact worldBlockCount_check postWorld "__fdopen" (e₀ := ⟨Fn.__fdopen.fn, place___fdopen⟩) (by rfl)
      (Fn.__fdopen.blocks_past place___fdopen) (by decide +kernel) he b body (by simpa [postWorld] using hp) hb
  · exact worldBlockCount_check postWorld "fopen" (e₀ := ⟨Fn.fopen.fn, place_fopen⟩) (by rfl)
      (Fn.fopen.blocks_past place_fopen) (by decide +kernel) he b body (by simpa [postWorld] using hp) hb
  · exact worldBlockCount_check postWorld "strchr" (e₀ := ⟨Fn.strchr.fn, place_strchr⟩) (by rfl)
      (Fn.strchr.blocks_past place_strchr) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__strchrnul" (e₀ := ⟨Fn.__strchrnul.fn, place___strchrnul⟩) (by rfl)
      (Fn.__strchrnul.blocks_past place___strchrnul) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "strlen" (e₀ := ⟨Fn.strlen.fn, place_strlen⟩) (by rfl)
      (Fn.strlen.blocks_past place_strlen) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__syscall_ret" (e₀ := ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩) (by rfl)
      (Fn.__syscall_ret.blocks_past place___syscall_ret) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__errno_location" (e₀ := ⟨Fn.__errno_location.fn, place___errno_location⟩) (by rfl)
      (Fn.__errno_location.blocks_past place___errno_location) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "memset" (e₀ := ⟨Fn.memset.fn, place_memset⟩) (by rfl)
      (Fn.memset.blocks_past place_memset) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__ofl_lock" (e₀ := ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩) (by rfl)
      (Fn.__ofl_lock.blocks_past place___ofl_lock) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__ofl_add" (e₀ := ⟨Fn.__ofl_add.fn, place___ofl_add⟩) (by rfl)
      (Fn.__ofl_add.blocks_past place___ofl_add) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__ofl_unlock" (e₀ := ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩) (by rfl)
      (Fn.__ofl_unlock.blocks_past place___ofl_unlock) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__lock" (e₀ := ⟨Fn.__lock.fn, place___lock⟩) (by rfl)
      (Fn.__lock.blocks_past place___lock) (by decide +kernel) he b body rfl hb
  · exact worldBlockCount_check postWorld "__unlock" (e₀ := ⟨Fn.__unlock.fn, place___unlock⟩) (by rfl)
      (Fn.__unlock.blocks_past place___unlock) (by decide +kernel) he b body rfl hb
  · contradiction

/-! ## 2. Pre-malloc `TimersExpired` transport for `HeapPre` and `HeapPost` -/

private theorem timersRest_currentProcess {a b : KernelData} (h : TimersExpired a b) :
    b.currentProcess? = a.currentProcess? := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timers_sameMem {a b : KernelData} (h : TimersExpired a b) : SameMem a b :=
  ⟨h.memory.1, h.memory.2.1, (expiredFileFrame h).1⟩

private theorem timers_append {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h2)

private theorem timers_setTask {a b : KernelData} {t : Tid} {task : Task}
    (h : TimersExpired a b) : TimersExpired (a.setTask t task) (b.setTask t task) :=
  h.mapKernel (fun k => k.setTask t task) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm, rfl⟩)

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

theorem heapPre_timers {c : HeapCall} {args : Regs} {m₀ m : KernelData}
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
     fun x hx hoff hout => (hp.frame.bytes x hx hoff hout).trans (memByte_sameMem sm _),
     ⟨hp.frame.files.1.trans sm.files, fun p hp' off hoff => by
       have := hp.frame.files.2 p (sm.files.symm ▸ hp') off hoff
       rw [sm.backing] at this; exact this⟩,
     kernelKept_of_preTimers times hp.frame.kernel⟩
  exact ⟨ret0, hp.inv, hp.inj, hp.errno, keep0, frame0, hp.sys, hp.dataBase,
    hp.keepAfterAtLeastOne, hp.df, hp.charge, hp.cold⟩

private theorem bytesKept_of_preTimers {m₀ m m' : KernelData} {A : List Range}
    (times : TimersExpired m₀ m) (h : BytesKept m m' A) : BytesKept m₀ m' A :=
  fun r hr i hi => (h r hr i hi).trans (memByte_sameMem (timers_sameMem times) _)

/-! ## 3. Non-heap stepping of `fopen` and `__fdopen` phases -/

private theorem fopenNormalizeBare {v m} (h : Fopen.NormRoom v m) :
    ∃ w k n, NonHeapSteps n (Fopen.block 5 Fn.fopen.b5 v m []) (Fopen.block 6 Fn.fopen.b6 w k []) ∧
      Fopen.Normal v m w k := by
  have jump : ∃ u, (Fopen.block 5 Fn.fopen.b5 v m []).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (Fopen.spilled v m) [.call "fopen" 6 (some ⟨64, Fopen.normPC⟩)]) ∧
      Llama2c.word u 7 = Llama2c.word v 0 ∧ Llama2c.word u 4 = Llama2c.word v 4 - 8 ∧ Llama2c.word u 53 = Llama2c.word v 53 ∧
      CalleeSavedKept v u := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b5_eval]; dsimp only
    erw [ite_eq_left h.write]; exact ⟨_, rfl, rfl, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨u, jump, raw, sp, fs, saved⟩ := jump
  let child : Call := ⟨u, Fopen.spilled v m⟩
  have fr := KeptBytes.store m (Llama2c.word v 4 - 8) Fopen.normPC
  have pc : child.ret = Fopen.normPC := by
    change memLoad (Fopen.spilled v m) (Llama2c.word u 4) 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.write
  have pre : (Musl.syscallRetSpec image.code).pre (u, Fopen.spilled v m) u (Fopen.spilled v m) := by
    refine ⟨rfl, rfl, ?_, ?_, fun err => h.errno (raw ▸ err) u sp fs⟩
    · change Readable _ (Llama2c.word u 4) 8; rw [sp]; exact fr.readable h.read
    · change child.ret.toNat < _; rw [pc]; decide
  obtain ⟨tCallee, o, henCallee, hexCallee, post⟩ := Musl.Stdio.syscallRet_within _ u _ pre
  obtain ⟨ret, val, kept, err, ok⟩ := Musl.Stdio.syscallRet_post child post
  have accept : Frame.accepts (some ⟨64, Fopen.normPC⟩) o.tag = true := by rw [ret.1, pc]; rfl
  have here : Thread.enter image "fopen" 6 o.values o.store [] =
      some (Fopen.block 6 Fn.fopen.b6 o.values o.store []) := by
    rw [Thread.enter_of_func Fopen.lookup]; rfl
  have hok0 : WorldOk helperWorld tCallee :=
    world_enterFn helperWorld_closed helperWorld_entry0 (s := []) rfl trivial henCallee
  obtain ⟨k1, uRet, nhs1, ret1, hu1⟩ :=
    nonHeapSteps_of_execWithin_world helperWorld_noHeap helperWorld_closed helperWorld_entry0 hexCallee hok0
  let frRet : List (Frame KernelData) := [.call "fopen" 6 (some ⟨64, Fopen.normPC⟩)]
  have henUnder : Thread.enterFn image "__syscall_ret" u (Fopen.spilled v m) frRet =
      some (tCallee.withStack (tCallee.stack ++ frRet)) := by
    rw [Thread.enterFn_stack (stack := []) frRet, henCallee, Thread.enterFn_stack_eq henCallee]; rfl
  rw [henUnder] at jump
  obtain ⟨k0, _, nhs0⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup jump
  have nhs1' := nhs1.append frRet
  have hretStep : (uRet.withStack (uRet.stack ++ frRet)).step image =
      .next (Fopen.block 6 Fn.fopen.b6 o.values o.store []) := by
    obtain ⟨F, hF, hlast, hstk, hdone⟩ := ret1
    have h1 : (uRet.withStack (uRet.stack ++ frRet)).step image = Thread.ret image frRet o := by
      rw [Thread.step_last (t := uRet.withStack (uRet.stack ++ frRet)) hF hlast]
      change Thread.transfer image uRet.fn uRet.label (uRet.stack ++ frRet) (uRet.cursor.finish (dialect image.code)) = _
      rw [hstk, List.nil_append, hdone]; rfl
    rw [h1]; change Thread.ret image [.call "fopen" 6 (some ⟨64, Fopen.normPC⟩)] o = _
    rw [Thread.ret_call, ite_eq_left accept, here]; rfl
  have nhsAll : NonHeapSteps ((k0 + k1) + 1)
      (Fopen.block 5 Fn.fopen.b5 v m []) (Fopen.block 6 Fn.fopen.b6 o.values o.store []) :=
    (nhs0.trans nhs1').trans (.succ (t := uRet.withStack (uRet.stack ++ frRet)) (helperWorld_noHeap _ _ hu1.1) hretStep (.zero _))
  have same : Llama2c.word o.values 4 = Llama2c.word v 4 := by
    rw [ret.2.1]; change Llama2c.word u 4 + 8 = _; rw [sp]; bv_omega
  have ranges : [(Llama2c.word v 4 - 8, 8)] ++ Musl.Stdio.errnoWrites child = Fopen.normRanges v m := by
    change _ ++ [(Llama2c.word u 4 - 16, 8), (Llama2c.word u 4 - 32, 8), (Musl.errnoSlot _ (Llama2c.word u 53), 4)] = _
    rw [sp, fs]; rfl
  refine ⟨o.values, o.store, _, nhsAll, saved.trans ret.2.2, same, ?_, ranges ▸ fr.trans kept, ?_,
    fun e => ok (raw ▸ e)⟩
  · rw [val]; change (if Musl.ErrorResult (Llama2c.word u 7) then -1 else Llama2c.word u 7) = _; rw [raw]
  · intro e; rw [← fs, ← raw]; exact err (raw ▸ e)

private theorem openArgsId0 : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 4)) 55)[j] = j := by
  decide +kernel

private theorem openBlock4Step0 (w : Regs) (m : KernelData) (outer : List (Frame KernelData)) :
    (Fopen.block 4 Fn.fopen.b4 w m outer).step image = .kernel w m (.block "fopen" 4 5 outer) := by
  apply KernelStep.instruction Fopen.openSite
  rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b4_eval, Thread.transfer_call_sys]
  congr 1
  change w.select (RegMap.args (entryMap (Fn.fopen.live 4)) 55) = w
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => w[j]) (openArgsId0 ⟨i, hi⟩)

private theorem fopenRequestNonHeap {c : Call} (h : OpenEntry.Room c) (outer : List (Frame KernelData)) :
    ∃ t w v k, Thread.enterFn image "fopen" c.args c.mem outer = some t ∧
      NonHeapSteps k t (Fopen.block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) outer) ∧
      (Fopen.block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) outer).step image =
        .kernel v (OpenEntry.requestMem c) (.block "fopen" 4 5 outer) ∧
      OpenEntry.Request c v ∧ v[22] = c.args[22] := by
  obtain ⟨t0, w, v, ent0, ⟨k, _, path0⟩, sys0, req, df⟩ := Fopen.request h []
  have hok0 : WorldOk reqWorld t0 :=
    world_enterFn reqWorld_closed reqWorld_entry0 (s := []) rfl trivial ent0
  obtain ⟨nhs0, _⟩ := nonHeapSteps_of_stepsN_world reqWorld_noHeap reqWorld_closed reqWorld_entry0 path0 hok0
  have nhs := nhs0.append outer
  rw [Thread.enterFn_stack_eq ent0] at nhs
  have ent : Thread.enterFn image "fopen" c.args c.mem outer = some (t0.withStack outer) := by
    rw [Thread.enterFn_stack (stack := []) outer, ent0]; rfl
  have hwv : w = v := by
    have h0 := openBlock4Step0 w (OpenEntry.requestMem c) []
    rw [h0] at sys0; cases sys0; rfl
  have sys : (Fopen.block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) outer).step image =
      .kernel v (OpenEntry.requestMem c) (.block "fopen" 4 5 outer) :=
    hwv ▸ openBlock4Step0 w (OpenEntry.requestMem c) outer
  exact ⟨t0.withStack outer, w, v, k, ent, nhs, sys, req, df⟩

private theorem fopenDeniedNonHeap {c v m} (r : Fopen.Saved c v) (room : Fopen.NormRoom v m)
    (bad : Musl.ErrorResult (Llama2c.word v 0)) (f : Fopen.Footer c m) (ret : c.Returnable)
    (apart : ∀ i : Fopen.Slot, i.val ≤ 4 → ∀ x ∈ Fopen.normRanges v m, Apart m (StackWords.slot c i) 8 x.1 x.2)
    (outer : List (Frame KernelData)) :
    ∃ o k u, NonHeapSteps k (Fopen.block 5 Fn.fopen.b5 v m outer) u ∧
      ReturnThread image outer o u ∧ u.fn ≠ "malloc" ∧ u.fn ≠ "free" ∧
      c.Returns o ∧ Llama2c.word o.values 0 = 0 ∧ o.values[22] = v[22] ∧
      KeptBytes m o.store (Fopen.normRanges v m) ∧
      memLoad o.store (Musl.errnoSlot (Fopen.spilled v m) (Llama2c.word v 53)) 32 = (-(Llama2c.word v 0)).setWidth 32 := by
  obtain ⟨w, k, n0, nhs0, norm⟩ := fopenNormalizeBare room
  have regs := r.kept norm.sp norm.saved
  have ax : Llama2c.word w 0 = -1 := norm.ax.trans (ite_eq_left bad)
  have ft := f.kept norm.frame apart
  have neg : ∃ w1, (Fopen.block 6 Fn.fopen.b6 w k []).blockStep image =
      .next (Fopen.block 15 Fn.fopen.b15 w1 k []) ∧ Fopen.Remain c w1 := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b6_eval]; unfold Llama2c.word at ax; rw [ax]
    simp only [BitVec.and_self, Refine.testFlags_SF]
    exact ⟨_, rfl, ⟨regs.sp, regs.r14, regs.r15, regs.ctrl⟩⟩
  obtain ⟨w1, hb6, rem1⟩ := neg
  have zero15 : ∃ w2, (Fopen.block 15 Fn.fopen.b15 w1 k []).blockStep image =
      .next (Fopen.block 12 Fn.fopen.b12 w2 k []) ∧ Fopen.Remain c w2 ∧ Llama2c.word w2 2 = 0 := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b15_eval]
    exact ⟨_, rfl, ⟨rem1.sp, rem1.r14, rem1.r15, rem1.ctrl⟩, rfl⟩
  obtain ⟨w2, hb15, rem2, dx2⟩ := zero15
  obtain ⟨o, hex12, abi, val, store⟩ := Fopen.finish ft ret rem2
  have hok12 : WorldOk postWorld (Fopen.block 12 Fn.fopen.b12 w2 k []) :=
    world_enter postWorld_closed (f := "fopen") (b := 12) (s := []) (by decide) trivial (by rw [Thread.enter_of_func Fopen.lookup]; rfl)
  obtain ⟨k12, u12, nhs12, ret12, hu12⟩ :=
    nonHeapSteps_of_execWithin_world postWorld_noHeap postWorld_closed postWorld_entry0 hex12 hok12
  obtain ⟨k6, _, nhs6⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup hb6
  obtain ⟨k15, _, nhs15⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup hb15
  have nhsBare := ((nhs0.trans nhs6).trans nhs15).trans nhs12
  have hexBare : ExecWithin image (((n0 + k6) + k15) + k12) (Fopen.block 5 Fn.fopen.b5 v m []) o :=
    ⟨_, u12, Nat.le_refl _, nhsBare.toStepsN, by simpa [Thread.ret] using ret12.step⟩
  have hEntry5 : Thread.enter image "fopen" 5 v m [] = some (Fopen.block 5 Fn.fopen.b5 v m []) := by
    rw [Thread.enter_of_func Fopen.lookup]; rfl
  have dfEq : o.values[22] = v[22] := Direction.within (by decide) hEntry5 hexBare
  have nhsOut := nhsBare.append outer
  have retOut : ReturnThread image outer o (u12.withStack (u12.stack ++ outer)) := by
    obtain ⟨F, hF, hlast, hstk, hdone⟩ := ret12
    exact ⟨F, hF, hlast, by simp [hstk], hdone⟩
  exact ⟨o, _, _, nhsOut, retOut, (postWorld_noHeap _ _ hu12.1).1, (postWorld_noHeap _ _ hu12.1).2,
    abi, val.trans dx2, dfEq, store ▸ norm.frame, store ▸ norm.errno bad⟩

private theorem fdopenToMallocBare {c : Call} (h : OpenEntry.Entry c) :
    ∃ t wM uM k, 0 < k ∧
      Thread.enterFn image "__fdopen" c.args c.mem [] = some t ∧
      Thread.enterFn image "malloc" wM (OpenEntry.callMem c true) [OpenEntry.calledFrame true] = some uM ∧
      NonHeapSteps k t uM ∧ OpenEntry.Live c true wM ∧ wM[22] = c.args[22] := by
  obtain ⟨v0, call0, stack0, ptr0, char0, regs0⟩ := OpenEntry.push h true []
  let inner : ModeSearch.Context := ⟨⟨v0, OpenEntry.linked c true⟩, OpenEntry.mode c, .validate⟩
  have sp0 : inner.rsp = c.rsp - 48 := stack0
  have pc0 : inner.ret = OpenEntry.returnPC true := by
    change memLoad (StackWords.save c (OpenEntry.spills c true) c.mem) (Llama2c.word v0 4) 64 = _
    rw [stack0, StackWords.save_append]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _
      ((StackWords.save_kept c (OpenEntry.pushed c true) c.mem).writable (h.room.write 6 (by decide)))
  have pre0 : ModeSearch.spec.pre inner v0 inner.mem :=
    ⟨⟨rfl, rfl⟩, h.ready (OpenEntry.spills c true) v0 .validate 6 (by decide) stack0 ptr0 char0
      (by change inner.ret.toNat < Memory.userLimit; rw [pc0]; decide)⟩
  obtain ⟨tStr, oStr, henStr, hexStr, postStr⟩ := ModeSearch.within _ v0 _ pre0
  obtain ⟨retStr, axStr, memStr⟩ := postStr
  have accStr : Frame.accepts (some ⟨64, OpenEntry.returnPC true⟩) oStr.tag = true := by
    rw [retStr.1, pc0]; decide
  have back1 : Thread.enter image "__fdopen" 1 oStr.values oStr.store [] =
      some (OpenEntry.verifyBlock true oStr.values oStr.store []) := by
    rw [Thread.enter_of_func Fdopen.lookup]; rfl
  have hokStr : WorldOk helperWorld tStr :=
    world_enterFn helperWorld_closed helperWorld_entry0 (s := []) rfl trivial henStr
  obtain ⟨kStr, uStr, nhsStr, retStrTh, huStr⟩ :=
    nonHeapSteps_of_execWithin_world helperWorld_noHeap helperWorld_closed helperWorld_entry0 hexStr hokStr
  let fr1 : List (Frame KernelData) := [.call "__fdopen" 1 (some ⟨64, OpenEntry.returnPC true⟩)]
  have henStrUnder : Thread.enterFn image "strchr" v0 (OpenEntry.linked c true) fr1 =
      some (tStr.withStack (tStr.stack ++ fr1)) := by
    rw [Thread.enterFn_stack (stack := []) fr1, henStr, Thread.enterFn_stack_eq henStr]; rfl
  change (OpenEntry.startBlock true c.args c.mem []).blockStep image =
      .ofOption (Thread.enterFn image "strchr" v0 (OpenEntry.linked c true) fr1) at call0
  rw [henStrUnder] at call0
  obtain ⟨kPush, _, nhsPush⟩ := nonHeapSteps_of_blockStep
    (show "__fdopen" ≠ "malloc" ∧ "__fdopen" ≠ "free" by decide) (OpenEntry.lookup true) call0
  have hret1 : (uStr.withStack (uStr.stack ++ fr1)).step image =
      .next (OpenEntry.verifyBlock true oStr.values oStr.store []) := by
    obtain ⟨F, hF, hlast, hstk, hdone⟩ := retStrTh
    have h1 : (uStr.withStack (uStr.stack ++ fr1)).step image = Thread.ret image fr1 oStr := by
      rw [Thread.step_last (t := uStr.withStack (uStr.stack ++ fr1)) hF hlast]
      change Thread.transfer image uStr.fn uStr.label (uStr.stack ++ fr1) (uStr.cursor.finish (dialect image.code)) = _
      rw [hstk, List.nil_append, hdone]; rfl
    rw [h1]; change Thread.ret image [.call "__fdopen" 1 (some ⟨64, OpenEntry.returnPC true⟩)] oStr = _
    rw [Thread.ret_call, ite_eq_left accStr, back1]; rfl
  have savedMem : oStr.store = StackWords.save c (OpenEntry.searched c true) c.mem := by
    rw [memStr, StackWords.save_append, ModeSearch.savedShift c inner.toCall 6 (n := 10) (by decide) sp0]
    change StackWords.save c [(7, Llama2c.word v0 3), (8, Strchr.returnPC), (9, 114)] _ = _
    rw [regs0.bx]
  have resStr : Llama2c.word oStr.values 0 = ModeSearch.allowed := axStr
  have yes1 : ∃ w1, (OpenEntry.verifyBlock true oStr.values oStr.store []).blockStep image =
      .next (OpenEntry.nextBlock true w1 oStr.store []) ∧
      Llama2c.word w1 4 = Llama2c.word oStr.values 4 ∧ CalleeSavedKept oStr.values w1 := by
    rw [Thread.blockStep_enter (OpenEntry.lookup true)]
    simp only [↓reduceIte]
    rw [Fn.__fdopen.b1_eval]
    unfold Llama2c.word at resStr; rw [resStr]
    simp only [BitVec.and_self, Refine.testFlags_ZF, show (ModeSearch.allowed == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func (OpenEntry.lookup true), OpenEntry.ir, Fn.__fdopen.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨w1, hb1, top1, keep1⟩ := yes1
  obtain ⟨k1, _, nhs1⟩ := nonHeapSteps_of_blockStep
    (show "__fdopen" ≠ "malloc" ∧ "__fdopen" ≠ "free" by decide) (OpenEntry.lookup true) hb1
  have stack1 : Llama2c.word w1 4 = StackWords.slot c (5 : OpenEntry.Slot) := by
    rw [top1, retStr.2.1, sp0]; unfold StackWords.slot; dsimp; bv_omega
  have regs1 : OpenEntry.Saved c true w1 := regs0.kept (retStr.2.2.trans keep1)
  have wr2 := (StackWords.save_kept c (OpenEntry.searched c true) c.mem).writable (h.room.write 6 (by decide))
  have saveAt2 : Value.get 64 w1[4] - 8 = StackWords.slot c (6 : OpenEntry.Slot) := by
    change Llama2c.word w1 4 - 8 = _; rw [stack1]; unfold StackWords.slot; dsimp; bv_omega
  have step2 : ∃ wM, (OpenEntry.nextBlock true w1 (StackWords.save c (OpenEntry.searched c true) c.mem) []).blockStep image =
      .ofOption (Thread.enterFn image "malloc" wM (OpenEntry.callMem c true) [OpenEntry.calledFrame true]) ∧
      OpenEntry.Live c true wM := by
    rw [Thread.blockStep_enter (OpenEntry.lookup true)]
    simp only [↓reduceIte]
    rw [Fn.__fdopen.b2_eval, saveAt2, image_code, ite_eq_left wr2,
      OpenEntry.callMem, OpenEntry.callSpills, StackWords.save_append]
    exact ⟨_, rfl, ⟨rfl, rfl, regs1.bx, regs1.bp, regs1.r12, regs1.r13, regs1.r14, regs1.r15, regs1.ctrl⟩⟩
  obtain ⟨wM, hb2, liveM⟩ := step2
  have foundM : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.malloc.fn, place_malloc⟩)
      (i := entries.findIdx (fun e => e.fn.name == "malloc")) rfl
  have entM : ∃ uM, Thread.enterFn image "malloc" wM (OpenEntry.callMem c true) [OpenEntry.calledFrame true] = some uM := by
    rw [Thread.enterFn_of_func foundM]; exact ⟨_, rfl⟩
  obtain ⟨uM, enterM⟩ := entM
  rw [enterM] at hb2
  obtain ⟨k2, hk2pos, nhs2⟩ := nonHeapSteps_of_blockStep
    (show "__fdopen" ≠ "malloc" ∧ "__fdopen" ≠ "free" by decide) (OpenEntry.lookup true) hb2
  have nhsAll : NonHeapSteps (((kPush + kStr) + 1) + k1 + k2) (OpenEntry.startBlock true c.args c.mem []) uM := by
    have h1 := ((nhsPush.trans (nhsStr.append fr1)).trans
      (.succ (t := uStr.withStack (uStr.stack ++ fr1)) (helperWorld_noHeap _ _ huStr.1) hret1 (.zero _))).trans nhs1
    rw [savedMem] at h1
    exact h1.trans nhs2
  have entStart : Thread.enterFn image "__fdopen" c.args c.mem [] = some (OpenEntry.startBlock true c.args c.mem []) := by
    rw [Thread.enterFn_of_func Fdopen.lookup]; rfl
  have dfM : wM[22] = c.args[22] :=
    Musl.Stdio.Direction.enterFnDF enterM (Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, nhsAll.toStepsN⟩
      (Musl.Stdio.Direction.startFn (s := []) (by decide) trivial entStart))
  exact ⟨_, wM, uM, _, by omega, entStart, enterM, nhsAll, liveM, dfM⟩

private theorem fopenToChildBare {c token v m} (r : Fopen.Saved c v) (room : Fopen.NormRoom v m)
    (ax : Llama2c.word v 0 = Fopen.fd token) (write : Writable code m (StackWords.slot c (6 : Fopen.Slot)) 8) :
    ∃ inner u k, Thread.enterFn image "__fdopen" inner.args inner.mem [Fopen.childFrame] = some u ∧
      NonHeapSteps k (Fopen.block 5 Fn.fopen.b5 v m []) u ∧
      Fopen.Child c inner (Fopen.spilled v m) token ∧ inner.args[22] = v[22] := by
  obtain ⟨w, k, n0, nhs0, norm⟩ := fopenNormalizeBare room
  have ok : ¬ Musl.ErrorResult (Llama2c.word v 0) := by rw [ax]; cases token <;> decide
  have val := norm.ax.trans (ite_eq_right (α := Ptr) ok)
  obtain rfl := norm.success ok
  have reg := r.kept norm.sp norm.saved
  have spill := KeptBytes.store m (Llama2c.word v 4 - 8) Fopen.normPC
  have axW : Llama2c.word w 0 = Fopen.fd token := val.trans ax
  have wrSp : Writable code (Fopen.spilled v m) (StackWords.slot c (6 : Fopen.Slot)) 8 := spill.writable write
  have pos6 : ∃ w1, (Fopen.block 6 Fn.fopen.b6 w (Fopen.spilled v m) []).blockStep image =
      .next (Fopen.block 7 Fn.fopen.b7 w1 (Fopen.spilled v m) []) ∧
      Fopen.Saved c w1 ∧ Llama2c.word w1 5 = Fopen.fd token ∧ Llama2c.word w1 8 = Fopen.fd token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b6_eval]; unfold Llama2c.word at axW; rw [axW]
    cases token <;> simp only [Fopen.fd, Bool.false_eq_true, ↓reduceIte, BitVec.and_self, Refine.testFlags_SF]
    all_goals exact ⟨_, rfl, ⟨⟨reg.sp, reg.r14, reg.r15, reg.ctrl⟩, reg.mode, reg.r12, reg.flags⟩, rfl, rfl⟩
  obtain ⟨w1, hb6, r1, bp1, id1⟩ := pos6
  have skip7 : ∃ w2, (Fopen.block 7 Fn.fopen.b7 w1 (Fopen.spilled v m) []).blockStep image =
      .next (Fopen.block 10 Fn.fopen.b10 w2 (Fopen.spilled v m) []) ∧
      Fopen.Saved c w2 ∧ Llama2c.word w2 5 = Fopen.fd token ∧ Llama2c.word w2 8 = Fopen.fd token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b7_eval]
    have fl : Value.get 64 w1[13] = 0 := r1.flags; rw [fl]
    exact ⟨_, rfl, ⟨⟨r1.sp, r1.r14, r1.r15, r1.ctrl⟩, r1.mode, r1.r12, rfl⟩, bp1, id1⟩
  obtain ⟨w2, hb7, r2, bp2, id2⟩ := skip7
  have atLink : Value.get 64 w2[4] - 8 = StackWords.slot c (6 : Fopen.Slot) := by
    change Llama2c.word w2 4 - 8 = _; rw [r2.sp]; unfold StackWords.slot; dsimp; bv_omega
  have jump10 : ∃ args, (Fopen.block 10 Fn.fopen.b10 w2 (Fopen.spilled v m) []).blockStep image =
      .ofOption (Thread.enterFn image "__fdopen" args (Fopen.childMem c (Fopen.spilled v m)) [Fopen.childFrame]) ∧
      Fopen.Child c ⟨args, Fopen.childMem c (Fopen.spilled v m)⟩ (Fopen.spilled v m) token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b10_eval, atLink, image_code, ite_eq_left wrSp]
    unfold Llama2c.word at id2; rw [id2]
    refine ⟨_, rfl, ⟨r2.mode, ?_, bp2, rfl, rfl, r2.r14, r2.r15, r2.ctrl⟩⟩
    cases token <;> rfl
  obtain ⟨args, hb10, child⟩ := jump10
  have entered : ∃ u, Thread.enterFn image "__fdopen" args (Fopen.childMem c (Fopen.spilled v m)) [Fopen.childFrame] = some u := by
    rw [Thread.enterFn_of_func Fdopen.lookup]; exact ⟨_, rfl⟩
  obtain ⟨u, ent⟩ := entered
  rw [ent] at hb10
  obtain ⟨k6, _, nhs6⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup hb6
  obtain ⟨k7, _, nhs7⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup hb7
  obtain ⟨k10, _, nhs10⟩ := nonHeapSteps_of_blockStep (show "fopen" ≠ "malloc" ∧ "fopen" ≠ "free" by decide) Fopen.lookup hb10
  have nhsAll := ((nhs0.trans nhs6).trans nhs7).trans nhs10
  have src5 : Thread.enter image "fopen" 5 v m [] = some (Fopen.block 5 Fn.fopen.b5 v m []) := by
    rw [Thread.enter_of_func Fopen.lookup]; rfl
  have dfEq : args[22] = v[22] :=
    Musl.Stdio.Direction.enterFnDF ent (Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, nhsAll.toStepsN⟩
      (show Musl.Stdio.Direction.Start v[22] (Fopen.block 5 Fn.fopen.b5 v m []) from ⟨"fopen", 5, v, m, [], by decide, trivial, rfl, src5⟩).running)
  exact ⟨⟨args, Fopen.childMem c (Fopen.spilled v m)⟩, u, _, ent, nhsAll, child, dfEq⟩

/-- Concrete post-malloc `__fdopen` return that retains the exact `HeapState` `J_m`
    (without hiding `J_m` inside an existential). -/
private theorem fdopenAfterMallocWithJ {tid} {a : Fdopen.Context} {v : Regs} {mid : Fdopen.Out}
    {rs : List (KernelState × Decision)} {J_m : HeapState}
    (h : Fdopen.TimerReady a) (r : OpenEntry.Live a.caller true v)
    (trace : HeapTrace (OpenEntry.callMem a.caller true).current (FileHeap.rule tid) rs)
    (hp : HeapPost (a.heap v) mid J_m)
    (kept : BytesKept (a.heap v).call.mem mid.store a.H.allocs)
    (ans : (Llama2c.word mid.values 0 = 0 ∧ J_m.allocs = a.H.allocs) ∨
      NewAlloc a.E mid.store a.H J_m (Llama2c.word mid.values 0) allocationBytes)
    (outer : List (Frame KernelData)) :
    ∃ o k u, NonHeapSteps k (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store outer) u ∧
      ReturnThread image outer o u ∧ u.fn ≠ "malloc" ∧ u.fn ≠ "free" ∧
      Fdopen.Outcome a o tid rs ∧
      Llama2c.word mid.values 0 = Llama2c.word o.values 0 ∧
      ((Llama2c.word o.values 0 = 0 ∧ J_m.allocs = a.H.allocs ∧ o.store = mid.store) ∨
        Fdopen.Finished a mid J_m o) := by
  have init := StackWords.save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem
  obtain ⟨b, mem⟩ := init.eq
  have old : DescriptorIs (a.heap v).call.mem a.kind.fd (.file a.inode) := by
    change DescriptorIs (StackWords.save _ _ _) _ _; rw [mem]; exact h.opened
  have desc : DescriptorIs mid.store a.kind.fd (.file a.inode) :=
    OpenLookup.allocatedAcrossHeap hp.frame old
  have live := Fdopen.resumed r hp
  have ft := Fdopen.footerAfterMalloc h.entry (a := a.heap v) rfl h.start hp h.foreign h.kept
  have hok3 : WorldOk postWorld (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store []) :=
    world_enter postWorld_closed (f := "__fdopen") (b := 3) (s := []) (by decide) trivial
      (by rw [Thread.enter_of_func Fdopen.lookup]; rfl)
  have flag {o n} (path : ExecWithin image n (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store []) o) :
      o.values[22].get 1 = 0 := by
    have entry : Thread.enter image "__fdopen" 3 mid.values mid.store [] =
        some (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store []) := by
      rw [Thread.enter_of_func Fdopen.lookup]; rfl
    rw [Direction.within (by decide) entry path]; exact hp.df
  rcases ans with ⟨null, unchanged⟩ | fresh
  · obtain ⟨o, done_, abi, ax, store⟩ := Fdopen.failed ft h.returns live.toRemain null
    obtain ⟨k, u, nhs, ret0, hu⟩ :=
      nonHeapSteps_of_execWithin_world postWorld_noHeap postWorld_closed postWorld_entry0 done_ hok3
    have retOut : ReturnThread image outer o (u.withStack (u.stack ++ outer)) := by
      obtain ⟨F, hF, hlast, hstk, hdone⟩ := ret0
      exact ⟨F, hF, hlast, by simp [hstk], hdone⟩
    have out : Fdopen.Outcome a o tid rs :=
      ⟨abi, trace, store ▸ desc, v, mid, J_m, r, hp, kept, null.trans ax.symm, flag done_,
        .inl ⟨ax, unchanged, store⟩⟩
    exact ⟨o, k, _, nhs.append outer, retOut, (postWorld_noHeap _ _ hu.1).1, (postWorld_noHeap _ _ hu.1).2,
      out, null.trans ax.symm, .inl ⟨ax, unchanged, store⟩⟩
  · obtain ⟨file, own⟩ := FileHeap.Storage.ofNewAlloc hp h.codeEq fresh
    have allocs : J_m.allocs = (Llama2c.word mid.values 0, allocationBytes) :: a.H.allocs := fresh.2.1
    have geometry := h.room v r mid J_m hp _ rfl file own allocs ft
    obtain ⟨o, done_, abi, ax, u_, k_, fresh_, g_, insert, xs, fr, writes⟩ :=
      Fdopen.success geometry live rfl hp.df h.returns h.regular h.number
    have opened := insert.opened g_ fresh_
    obtain ⟨ys, fr'⟩ := insert.frame
    obtain ⟨b', equal⟩ := (fr.trans fr').eq
    have descriptor : DescriptorIs o.store a.kind.fd (.file a.inode) := by rw [equal]; exact desc
    obtain ⟨k, u, nhs, ret0, hu⟩ :=
      nonHeapSteps_of_execWithin_world postWorld_noHeap postWorld_closed postWorld_entry0 done_ hok3
    have retOut : ReturnThread image outer o (u.withStack (u.stack ++ outer)) := by
      obtain ⟨F, hF, hlast, hstk, hdone⟩ := ret0
      exact ⟨F, hF, hlast, by simp [hstk], hdone⟩
    have fin : Fdopen.Finished a mid J_m o := by
      refine ⟨?_, ?_, ax ▸ opened, k_, xs, fr, ax ▸ writes, ax ▸ insert⟩
      · change FileHeap.owns J_m o.store (Llama2c.word o.values 0) _; rw [ax]; exact own
      · rw [ax]; exact allocs
    have out : Fdopen.Outcome a o tid rs :=
      ⟨abi, trace, descriptor, v, mid, J_m, r, hp, kept, ax.symm, flag done_,
        .inr ⟨fin.owned, fin.allocs, fin.file, fin.memory⟩⟩
    exact ⟨o, k, _, nhs.append outer, retOut, (postWorld_noHeap _ _ hu.1).1, (postWorld_noHeap _ _ hu.1).2,
      out, ax.symm, .inr fin⟩

/-! ## 4. Helper lemmas for `NoEntry`, `Callers`, and `malloc` entry/RET -/

theorem callers_length_le {P : Sym → Prop} {outer stk : List (Frame KernelData)}
    (h : Callers P outer stk) : outer.length ≤ stk.length := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => simp only [List.length_cons]; omega

theorem noEntry_step {l ds now} {d : Decision}
    (prior : OrdinaryTravel.NoEntry l ds now)
    (cur : ¬ publicAt l now) :
    OrdinaryTravel.NoEntry l ds (now ++ [d]) := by
  intro e lo hi lt
  simp only [List.length_append, List.length_singleton] at lt
  have leNow : e <+: now := List.prefix_of_prefix_length_le hi ⟨[d], rfl⟩ (by omega)
  by_cases heq : e.length = now.length
  · obtain rfl := leNow.eq_of_length_le (by omega)
    exact cur
  · exact prior e lo leNow (by omega)

theorem notPublic_of_user {l ds start outer now x u}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (run : Running x l.tid u)
    (safe : u.fn ≠ "malloc" ∧ u.fn ≠ "free") :
    ¬ publicAt l now := by
  rintro ⟨pc, n, atPc, req⟩
  have hpc := (w.interiorPC inside).2 run
  have hrip : (atPrefix l now).RIP = pc := atPc.rip
  rw [hrip] at hpc
  have hne : pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127 :=
    ⟨hpc.2.2.2.2.1 safe.1, hpc.1, hpc.2.2.2.2.2 safe.2⟩
  unfold publicRequest at req
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at req
  exact nomatch req

private theorem notPublic_of_pending {l ds start outer now x f site cont stk regs}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (pend : PendingCall x l.tid f site cont stk regs) :
    ¬ publicAt l now := by
  rintro ⟨pc, n, atPc, req⟩
  have loc := w.location inside
  cases loc with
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

theorem noReturn_of_noEntry {l ds now}
    (closed : heapCallsClosed l ds)
    (hpre : ds <+: now)
    (noEnt : OrdinaryTravel.NoEntry l ds now) :
    ∃ turns, now = ds ++ turns ∧ NoReturn l ds turns := by
  obtain ⟨turns, rfl⟩ := hpre
  refine ⟨turns, rfl, ?_⟩
  have out : OrdinaryTravel.OutsideHeap l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    closed e sub lt ⟨pc, n, at_, req⟩
  exact OrdinaryTravel.noReturn noEnt out.noCrossing

theorem closed_of_noEntry {l ds now}
    (closed : heapCallsClosed l ds)
    (hpre : ds <+: now)
    (noEnt : OrdinaryTravel.NoEntry l ds now) :
    heapCallsClosed l now := by
  have out : OrdinaryTravel.OutsideHeap l ds := fun e sub lt ⟨pc, n, at_, req⟩ =>
    closed e sub lt ⟨pc, n, at_, req⟩
  have out' := out.travel hpre noEnt
  exact fun e sub lt ⟨pc, n, at_, req⟩ => out' e sub lt ⟨pc, n, at_, req⟩

private theorem mallocEntryFacts {l : Launch} {mStart : List Decision} {xM : VM.State image}
    {args : Regs} {stk : List (Frame KernelData)} {t : Thread KernelData}
    (enter : Thread.enterFn image "malloc" args xM.machine.external stk = some t)
    (ag : Agrees instrs.lifting xM) (run : Running xM l.tid t)
    (ex : (Ladder.trace P l.initial mStart).ending = .exhausted)
    (atM : atPrefix l mStart = xM.machine) :
    AtPC l (atPrefix l mStart) 0x40639d ∧
      Llama2c.word args 4 = reg xM.machine .rsp ∧
      Llama2c.word args 7 = reg xM.machine .rdi := by
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.malloc.fn, place_malloc⟩)
      (i := entries.findIdx (fun e => e.fn.name == "malloc")) rfl
  rw [Thread.enterFn_of_func fn] at enter; cases enter
  have rel := running_relation ag run
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  have linked : image.entry "malloc" = some ⟨Fn.malloc.fn, place_malloc⟩ := rfl
  change image.entry "malloc" = some e at found
  cases Option.some.inj (found.symm.trans linked)
  refine ⟨⟨⟨_, ex, rfl⟩, atM ▸ run.current, atM ▸ run.user, atM ▸ rip⟩,
    congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2,
    congrArg (Value.get 64) (rel.boundary.at_knows 7 7
      (by change (7, 7) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2⟩

private theorem fdopenB3AtRet {l : Launch} {mEnd : List Decision} {xEnd : VM.State image}
    {mid : Fdopen.Out} {stk : List (Frame KernelData)}
    (ag : Agrees instrs.lifting xEnd)
    (run : Running xEnd l.tid (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store stk))
    (ex : (Ladder.trace P l.initial mEnd).ending = .exhausted)
    (atE : atPrefix l mEnd = xEnd.machine) :
    AtPC l (atPrefix l mEnd) (OpenEntry.calledPC true) ∧
      Llama2c.word mid.values 4 = reg (atPrefix l mEnd) .rsp ∧
      Llama2c.word mid.values 0 = reg (atPrefix l mEnd) .rax ∧
      mid.store = (atPrefix l mEnd).external := by
  have rel := running_relation ag run
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  have linked : image.entry "__fdopen" = some ⟨Fn.__fdopen.fn, place___fdopen⟩ := rfl
  change image.entry "__fdopen" = some e at found
  cases Option.some.inj (found.symm.trans linked)
  refine ⟨⟨⟨_, ex, rfl⟩, atE ▸ run.current, atE ▸ run.user, atE ▸ rip⟩, ?_, ?_, ?_⟩
  · rw [atE]
    exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.__fdopen.live 3); decide +kernel)).2
  · rw [atE]
    exact congrArg (Value.get 64) (rel.boundary.at_knows 0 0
      (by change (0, 0) ∈ entryMap (Fn.__fdopen.live 3); decide +kernel)).2
  · rw [atE]; exact rel.store

/-! ## 5. Concrete `FopenWalkOutcome` and 3-phase automaton -/

/-- Exact receipts and concrete post-malloc `HeapState` `J'` delivered by
    following `fopen`'s physical walk from `ds` to its first matching RET
    `finish = (ds ++ q) ++ [.run i]`. -/
inductive FopenWalkOutcome (l : Launch) (ds finish : List Decision)
    (a : Fopen.Context) (out : Fopen.Out) (rs : List (KernelState × Decision)) :
    HeapState → Prop where
  | denied
      (walkRec : CallLegs.WalkReceipts l finish ds finish)
      (closedEnd : heapCallsClosed l finish)
      (noRet : ∃ turns, finish = ds ++ turns ∧ NoReturn l ds turns)
      (ret : a.caller.Returns out) (df : out.values[22].get 1 = 0)
      {e v m raw nominal}
      (reply : Fopen.TimerReply a l.tid e raw m)
      (bad : Musl.ErrorResult raw) (ax : Llama2c.word v 0 = raw) (saved : Fopen.Saved a.caller v)
      (zero : Llama2c.word out.values 0 = 0)
      (normFr : KeptBytes m nominal (Fopen.normRanges v m))
      (errno : memLoad nominal (Musl.errnoSlot (Fopen.spilled v m) (Llama2c.word v 53)) 32 = (-raw).setWidth 32)
      (expiry : TimersExpired nominal out.store)
      (logEq : rs = [e]) :
      FopenWalkOutcome l ds finish a out rs a.H
  | opened (mStart mEnd : List Decision) (J' : HeapState)
      (walkRec : CallLegs.WalkReceipts l finish ds finish)
      (closedEnd : heapCallsClosed l finish)
      (before : ∃ turns, mStart = ds ++ turns ∧ NoReturn l ds turns)
      (retCall : ReturnedCall l mStart mEnd (some allocationBytes))
      (after : ∃ turns, finish = mEnd ++ turns ∧ NoReturn l mEnd turns)
      (invStart : HeapInv (heapEnv l) (atPrefix l mStart).external a.H)
      (invEnd : HeapInv (heapEnv l) (atPrefix l mEnd).external J')
      (raxEq : Llama2c.word out.values 0 = reg (atPrefix l mEnd) .rax)
      (pays : MapperPops l ds finish [allocationBytes])
      (ret : a.caller.Returns out) (df : out.values[22].get 1 = 0)
      {e m v inner} {mid nominal : Fdopen.Out} {fdLog}
      (reply : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
      (saved : Fopen.Saved a.caller v)
      (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
      (fdOutcome : Fdopen.Outcome (a.wrap inner) nominal l.tid fdLog)
      (endAt : Fdopen.EndAt (a.wrap inner) nominal J')
      (fdTimers : TimersExpired nominal.store mid.store)
      (sameMid : mid = { nominal with store := mid.store })
      (nz : Llama2c.word mid.values 0 ≠ 0)
      (valEq : Llama2c.word out.values 0 = Llama2c.word mid.values 0)
      (expiry : TimersExpired mid.store out.store)
      (logEq : rs = e :: fdLog) :
      FopenWalkOutcome l ds finish a out rs J'
  | failed (mStart mEnd : List Decision) (J' : HeapState)
      (walkRec : CallLegs.WalkReceipts l finish ds finish)
      (closedEnd : heapCallsClosed l finish)
      (before : ∃ turns, mStart = ds ++ turns ∧ NoReturn l ds turns)
      (retCall : ReturnedCall l mStart mEnd (some allocationBytes))
      (after : ∃ turns, finish = mEnd ++ turns ∧ NoReturn l mEnd turns)
      (invStart : HeapInv (heapEnv l) (atPrefix l mStart).external a.H)
      (invEnd : HeapInv (heapEnv l) (atPrefix l mEnd).external J')
      (raxEq : Llama2c.word out.values 0 = reg (atPrefix l mEnd) .rax)
      (pays : MapperPops l ds finish [allocationBytes])
      (ret : a.caller.Returns out) (df : out.values[22].get 1 = 0)
      {e m v inner} {mid nominal : Fdopen.Out} {fdLog close nomClose}
      (reply : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
      (saved : Fopen.Saved a.caller v)
      (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
      (fdOutcome : Fdopen.Outcome (a.wrap inner) nominal l.tid fdLog)
      (endAt : Fdopen.EndAt (a.wrap inner) nominal J')
      (fdTimers : TimersExpired nominal.store mid.store)
      (sameMid : mid = { nominal with store := mid.store })
      (zMid : Llama2c.word mid.values 0 = 0)
      (closed : Fopen.TimerClosed l.tid a.token close mid.store nomClose)
      (zero : Llama2c.word out.values 0 = 0)
      (expiry : TimersExpired nomClose out.store)
      (logEq : rs = e :: fdLog ++ [close]) :
      FopenWalkOutcome l ds finish a out rs J'

/-- Bundled receipts collected at the exact first RET `mEnd` of nested
    `malloc(1264)` inside `fopen`. -/
structure MallocReceipts (l : Launch) (ds : List Decision) (a : Fopen.Context) where
  mStart : List Decision
  mEnd : List Decision
  J' : HeapState
  e : Fopen.Event
  regs : Regs
  mOpen : KernelData
  inner : Call
  wM : Regs
  midM : Fdopen.Out
  rsM : List (KernelState × Decision)
  nominalFd : Fdopen.Out
  saved : Fopen.Saved a.caller regs
  mem : Fopen.ReplyMemory a.caller mOpen
  opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) mOpen
  child : Fopen.Child a.caller inner (Fopen.spilled regs mOpen) a.token
  ready : Fdopen.TimerReady (a.wrap inner)
  outerW : Fopen.OuterWords a.caller (a.wrap inner)
  live : OpenEntry.Live inner true wM
  dfM : wM[22] = inner.args[22]
  hp0 : HeapPost ((a.wrap inner).heap wM) midM J' 720
  trace0 : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule l.tid) rsM
  kept0 : BytesKept (OpenEntry.callMem inner true) midM.store (a.wrap inner).H.allocs
  ans0 : (Llama2c.word midM.values 0 = 0 ∧ J'.allocs = (a.wrap inner).H.allocs) ∨
    NewAlloc (a.wrap inner).E midM.store (a.wrap inner).H J' (Llama2c.word midM.values 0) allocationBytes
  storeEnd : midM.store = (atPrefix l mEnd).external
  before : ∃ turns, mStart = ds ++ turns ∧ NoReturn l ds turns
  retCall : ReturnedCall l mStart mEnd (some allocationBytes)
  invStart : HeapInv (heapEnv l) (atPrefix l mStart).external a.H
  invEnd : HeapInv (heapEnv l) (atPrefix l mEnd).external J'
  raxEnd : Llama2c.word midM.values 0 = reg (atPrefix l mEnd) .rax
  mpEnd : MapperPops l ds mEnd [allocationBytes]
  closedEnd : heapCallsClosed l mEnd
  walkEnd : CallLegs.WalkReceipts l mEnd ds mEnd
  fdOutcome : Fdopen.Outcome (a.wrap inner) nominalFd l.tid rsM
  endAt : Fdopen.EndAt (a.wrap inner) nominalFd J'
  initAt : Fdopen.InitializedAt (a.wrap inner) midM nominalFd J'
  valEqFd : Llama2c.word midM.values 0 = Llama2c.word nominalFd.values 0

/-- 3-phase (10-stage) automaton tracking every step of `fopen` from entry
    `ds` through its first matching outer RET. Non-heap spans are kept in bare
    form (`srcBare`) and lifted to `outer` (or `Fopen.childFrame :: outer`
    inside `__fdopen`) inside `shift`, so intermediate steps can never satisfy
    an outer `ReturnThread`. -/
inductive FopenStage (l : Launch) (ds : List Decision) (start : VM.State image)
    (outer : List (Frame KernelData)) (a : Fopen.Context) :
    List Decision → VM.State image → List (KernelState × Decision) → Prop where
  | toOpen {now x k srcBare actual w vReq}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare (Fopen.block 4 Fn.fopen.b4 w (Fopen.input a.caller) []))
      (sys : (Fopen.block 4 Fn.fopen.b4 w (Fopen.input a.caller) []).step image =
        .kernel vReq (Fopen.input a.caller) (.block "fopen" 4 5 []))
      (req : OpenEntry.Request a.caller vReq) (df : vReq[22] = a.caller.args[22])
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FopenStage l ds start outer a now x []
  | pendingOpen {now x vReq regs mCall}
      (call : CallAt instrs.lifting l.tid vReq (Fn.fopen.ir place_fopen) "fopen" 4 5 outer
        (TimersExpired (Fopen.input a.caller)) x regs mCall)
      (req : OpenEntry.Request a.caller vReq) (df : vReq[22] = a.caller.args[22])
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FopenStage l ds start outer a now x []
  | deniedTail {now x k srcBare actual uEndBare o e v m raw}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uEndBare) (ret : ReturnThread image [] o uEndBare)
      (uSafe : uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free")
      (reply : Fopen.TimerReply a l.tid e raw m)
      (bad : Musl.ErrorResult raw) (ax : Llama2c.word v 0 = raw) (saved : Fopen.Saved a.caller v)
      (abi : a.caller.Returns o) (zero : Llama2c.word o.values 0 = 0) (df : o.values[22].get 1 = 0)
      (normFr : KeptBytes m o.store (Fopen.normRanges v m))
      (errno : memLoad o.store (Musl.errnoSlot (Fopen.spilled v m) (Llama2c.word v 53)) 32 = (-raw).setWidth 32)
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FopenStage l ds start outer a now x [e]
  | toMalloc {now x k srcBare actual e regs m inner wM uM1}
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps (k + 1) srcBare uM1)
      (saved : Fopen.Saved a.caller regs) (mem : Fopen.ReplyMemory a.caller m)
      (opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
      (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
      (ready : Fdopen.TimerReady (a.wrap inner))
      (outerW : Fopen.OuterWords a.caller (a.wrap inner))
      (live : OpenEntry.Live inner true wM) (df : wM[22] = inner.args[22])
      (clear : inner.args[22].get 1 = 0)
      (enterM : Thread.enterFn image "malloc" wM (OpenEntry.callMem inner true)
        [OpenEntry.calledFrame true, Fopen.childFrame] = some uM1)
      (noEnt : OrdinaryTravel.NoEntry l ds now) :
      FopenStage l ds start outer a now x [e]
  | inMalloc {now x mStart xM actualM e regs m inner wM uM rsM}
      (saved : Fopen.Saved a.caller regs) (mem : Fopen.ReplyMemory a.caller m)
      (opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
      (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
      (ready : Fdopen.TimerReady (a.wrap inner))
      (outerW : Fopen.OuterWords a.caller (a.wrap inner))
      (live : OpenEntry.Live inner true wM) (df : wM[22] = inner.args[22])
      (clear : inner.args[22].get 1 = 0)
      (enterM : Thread.enterFn image "malloc" wM (OpenEntry.callMem inner true)
        (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) = some uM)
      (timesM : TimersExpired (OpenEntry.callMem inner true) xM.machine.external)
      (enterPhys : Thread.enterFn image "malloc" wM xM.machine.external
        (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) = some actualM)
      (agM : Agrees instrs.lifting xM) (runM : Running xM l.tid actualM) (onlyM : OnlyTask xM.machine l.tid)
      (floorM : 0x401100 ≤ (reg xM.machine .rsp).toNat)
      (sockM : ∀ id, xM.machine.external.socket? id = none) (zombM : NoExternalZombie xM.machine.external)
      (before : ∃ turns, mStart = ds ++ turns ∧ NoReturn l ds turns)
      (noEntM : OrdinaryTravel.NoEntry l ds mStart)
      (walkBefore : CallLegs.WalkReceipts l mStart ds mStart)
      (mpBefore : MapperPops l ds mStart [])
      (closedM : heapCallsClosed l mStart)
      (mPath : AllocatorInterior l instrs mStart xM
        (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) now x)
      (mLog : NativeReplies l mStart now rsM) :
      FopenStage l ds start outer a now x (e :: rsM)
  | afterMallocFdopen {now x k srcBare actual uFdRetBare} (R : MallocReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ (Fopen.childFrame :: outer))) actual)
      (steps : NonHeapSteps k srcBare uFdRetBare)
      (retFd : ReturnThread image [] R.nominalFd uFdRetBare)
      (uSafe : uFdRetBare.fn ≠ "malloc" ∧ uFdRetBare.fn ≠ "free")
      (mEndPre : R.mEnd <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.mEnd now) :
      FopenStage l ds start outer a now x (R.e :: R.rsM)
  | afterMallocOpened {now x k srcBare actual uEndBare o} {midActual : Fdopen.Out} (R : MallocReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uEndBare) (ret : ReturnThread image [] o uEndBare)
      (uSafe : uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free")
      (fdTimers : TimersExpired R.nominalFd.store midActual.store)
      (sameMid : midActual = { R.nominalFd with store := midActual.store })
      (nz : Llama2c.word midActual.values 0 ≠ 0)
      (abi : a.caller.Returns o) (valEq : Llama2c.word o.values 0 = Llama2c.word midActual.values 0)
      (df : o.values[22].get 1 = 0) (storeEq : o.store = midActual.store)
      (mEndPre : R.mEnd <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.mEnd now) :
      FopenStage l ds start outer a now x (R.e :: R.rsM)
  | afterMallocToClose {now x k srcBare actual} {midActual : Fdopen.Out} {wClose} (R : MallocReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare (Fopen.block 17 Fn.fopen.b17 wClose midActual.store []))
      (fdTimers : TimersExpired R.nominalFd.store midActual.store)
      (sameMid : midActual = { R.nominalFd with store := midActual.store })
      (zMid : Llama2c.word midActual.values 0 = 0)
      (footer : Fopen.Footer a.caller midActual.store)
      (kernel : Musl.CallsReady midActual.store)
      (desc : DescriptorIs midActual.store a.kind.fd (.file a.inode))
      (dfFd : midActual.values[22].get 1 = 0)
      (reqClose : Fopen.Cleanup a.caller wClose a.token)
      (reqDf : wClose[22] = midActual.values[22])
      (mEndPre : R.mEnd <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.mEnd now) :
      FopenStage l ds start outer a now x (R.e :: R.rsM)
  | afterMallocPendingClose {now x} {midActual : Fdopen.Out} {wClose regs mCall} (R : MallocReceipts l ds a)
      (call : CallAt instrs.lifting l.tid wClose (Fn.fopen.ir place_fopen) "fopen" 17 18 outer
        (TimersExpired midActual.store) x regs mCall)
      (fdTimers : TimersExpired R.nominalFd.store midActual.store)
      (sameMid : midActual = { R.nominalFd with store := midActual.store })
      (zMid : Llama2c.word midActual.values 0 = 0)
      (footer : Fopen.Footer a.caller midActual.store)
      (kernel : Musl.CallsReady midActual.store)
      (desc : DescriptorIs midActual.store a.kind.fd (.file a.inode))
      (dfFd : midActual.values[22].get 1 = 0)
      (reqClose : Fopen.Cleanup a.caller wClose a.token)
      (reqDf : wClose[22] = midActual.values[22])
      (mEndPre : R.mEnd <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.mEnd now) :
      FopenStage l ds start outer a now x (R.e :: R.rsM)
  | afterMallocClosed {now x k srcBare actual uEndBare o} {midActual : Fdopen.Out} {closeEv nomClose} (R : MallocReceipts l ds a)
      (run : Running x l.tid actual)
      (shift : Shifted (srcBare.withStack (srcBare.stack ++ outer)) actual)
      (steps : NonHeapSteps k srcBare uEndBare) (ret : ReturnThread image [] o uEndBare)
      (uSafe : uEndBare.fn ≠ "malloc" ∧ uEndBare.fn ≠ "free")
      (fdTimers : TimersExpired R.nominalFd.store midActual.store)
      (sameMid : midActual = { R.nominalFd with store := midActual.store })
      (zMid : Llama2c.word midActual.values 0 = 0)
      (closed : Fopen.TimerClosed l.tid a.token closeEv midActual.store nomClose)
      (abi : a.caller.Returns o) (zero : Llama2c.word o.values 0 = 0)
      (df : o.values[22].get 1 = 0) (storeEq : o.store = nomClose)
      (mEndPre : R.mEnd <+: now)
      (noEnt : OrdinaryTravel.NoEntry l R.mEnd now) :
      FopenStage l ds start outer a now x (R.e :: R.rsM ++ [closeEv])

/-! ### Shared single-step helpers for pure `NonHeapSteps` and `CallAt` states -/

theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

private theorem mallocTight720_post_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (mallocTightSpec 720 Rule).post c { o with store := k } rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace, H, h, bytes, result⟩
  refine ⟨trace, H, ⟨h.returns, h.inv.expired, AllInjective.expired h.inj, h.errno.expired, h.keep,
    ⟨h.frame.mappings, h.frame.bytes, h.frame.files, h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd, h.dataBase,
    fun a ha => ⟨(h.keepAfterAtLeastOne a ha).1, readable_expired (h.keepAfterAtLeastOne a ha).2⟩,
    h.df, h.charge, h.cold⟩, bytes, ?_⟩
  rcases result with h | ⟨nz, alloc, rd, wr⟩
  · exact .inl h
  · exact .inr ⟨nz, alloc, readable_expired rd, writable_expired wr⟩

private theorem malloc_rankedReturn720 (rule : KernelState × Decision → Prop) :
    AdmittedReturn "malloc" (mallocTightSpec 720 rule)
      (fun l e s st => RankedReturn l e s st (mallocTightSpec 720 rule)) :=
  rankedReturn_of_contract (malloc_scratch_le rule) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet, h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current, rule, fun _ _ p => p.1, fun _ _ _ p seen => ⟨seen, p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => mallocTight720_post_expiry rule c rs o)

private theorem timersExpired_expiryKeeps (m₀ : KernelData) : ExpiryKeeps (TimersExpired m₀) :=
  fun _ _ _ _ _ tm found target armed h => h.appendExpiry tm found target armed

private theorem fopenEntrySp {l : Launch} {start : VM.State image} {args outer t}
    (enter : Thread.enterFn image "fopen" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) :
    Llama2c.word args 4 = reg start.machine .rsp := by
  rw [Thread.enterFn_of_func Fopen.lookup] at enter; cases enter
  have rel := running_relation ag run
  exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
    (by change (4, 4) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2

private theorem interior_startPhysical {l : Launch} {entry start outer now x}
    (inside : AllocatorInterior l instrs entry start outer now x) :
    (Ladder.trace P l.initial entry).ending = .exhausted ∧ atPrefix l entry = start.machine := by
  induction inside with
  | entryState ex at_ => exact ⟨ex, at_⟩
  | step _ _ _ ih => exact ih

theorem returnThread_unique {outer o1 o2 u}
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

theorem shifted_returnedStore {src actual : Thread KernelData}
    {outer : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    (locAct : ExpiryLocal image.code actual.cursor.body)
    (shift : Shifted (src.withStack (src.stack ++ outer)) actual)
    (ret : ReturnThread image [] o src) :
    ∃ k, TimersExpired o.store k ∧ ReturnThread image outer { o with store := k } actual := by
  have locSrc : ExpiryLocal image.code (src.withStack (src.stack ++ outer)).cursor.body := by
    obtain ⟨_, _, rfl⟩ := shift; exact locAct
  exact shift.returnedStore locSrc (returnThread_append ret)

theorem not_returnThread_of_shifted_next {t u actual : Thread KernelData}
    {outer : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count}
    (locAct : ExpiryLocal image.code actual.cursor.body)
    (inst : t.step image = .next u)
    (shift : Shifted (t.withStack (t.stack ++ outer)) actual)
    (ret : ReturnThread image outer o actual) : False := by
  have locBare : ExpiryLocal image.code t.cursor.body := by
    obtain ⟨_, _, rfl⟩ := shift; exact locAct
  exact not_returnThread_of_shifted_bare_next locBare inst shift ret

theorem not_returnThread_of_kernel {t : Thread KernelData} {args k cont outer o}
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
    | signal _ =>
      cases hret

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
  | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

private theorem step_nonHeap_succ {l ds start outer now x y d n src u next actual}
    (w : Walked fileInteriorClosure l ds start outer)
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

private theorem expiredRoom {a b ptr token} (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

private theorem openArgsId : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 4)) 55)[j] = j := by
  decide +kernel

theorem openBlock4Step (w : Regs) (m : KernelData) (outer : List (Frame KernelData)) :
    (Fopen.block 4 Fn.fopen.b4 w m outer).step image = .kernel w m (.block "fopen" 4 5 outer) := by
  apply KernelStep.instruction Fopen.openSite
  rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b4_eval, Thread.transfer_call_sys]
  congr 1
  change w.select (RegMap.args (entryMap (Fn.fopen.live 4)) 55) = w
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => w[j]) (openArgsId ⟨i, hi⟩)

private theorem enterMallocStage {l ds start outer a now x e regs m inner wM uM1 actual}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (closed0 : heapCallsClosed l ds)
    (spStart : a.caller.rsp = reg start.machine .rsp)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (run : Running x l.tid actual)
    (shift : Shifted (uM1.withStack (uM1.stack ++ outer)) actual)
    (saved : Fopen.Saved a.caller regs) (mem : Fopen.ReplyMemory a.caller m)
    (opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
    (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
    (ready : Fdopen.TimerReady (a.wrap inner))
    (outerW : Fopen.OuterWords a.caller (a.wrap inner))
    (live : OpenEntry.Live inner true wM) (df : wM[22] = inner.args[22])
    (clear : inner.args[22].get 1 = 0)
    (enterM1 : Thread.enterFn image "malloc" wM (OpenEntry.callMem inner true)
      [OpenEntry.calledFrame true, Fopen.childFrame] = some uM1)
    (noEnt : OrdinaryTravel.NoEntry l ds now) :
    FopenStage l ds start outer a now x [e] := by
  have ag := w.agrees inside
  have only := w.onlyTask inside
  have cf := w.callFacts inside
  have fnM : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.malloc.fn, place_malloc⟩)
      (i := entries.findIdx (fun e => e.fn.name == "malloc")) rfl
  rw [Thread.enterFn_of_func fnM] at enterM1
  cases enterM1
  have enterM : Thread.enterFn image "malloc" wM (OpenEntry.callMem inner true)
      (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) =
      some ((Thread.mk "malloc" (Fn.malloc.ir place_malloc).entry 0
        ⟨wM, Fn.malloc.b0 place_malloc, OpenEntry.callMem inner true⟩
        [OpenEntry.calledFrame true, Fopen.childFrame]).withStack
        ([OpenEntry.calledFrame true, Fopen.childFrame] ++ outer)) := by
    rw [Thread.enterFn_of_func fnM]; rfl
  obtain ⟨kM, timesM, hactEq⟩ := shift
  have hstoreAct : actual.cursor.store = x.machine.external := (running_relation ag run).store
  have hkEq : kM = x.machine.external := by
    have : actual.cursor.store = kM := by rw [hactEq]; rfl
    exact this.symm.trans hstoreAct
  subst hkEq
  change TimersExpired (OpenEntry.callMem inner true) x.machine.external at timesM
  have enterPhys : Thread.enterFn image "malloc" wM x.machine.external
      (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) = some actual := by
    rw [Thread.enterFn_of_func fnM, hactEq]; rfl
  have hspM : Llama2c.word wM 4 = reg x.machine .rsp :=
    (mallocEntryFacts enterPhys ag run inside.physical.1 inside.physical.2).2.1
  have floorM : 0x401100 ≤ (reg x.machine .rsp).toNat := by
    rw [← hspM]
    have hspEq : Llama2c.word wM 4 = a.caller.rsp - 96 := by
      rw [live.stack]; unfold StackWords.slot; rw [child.sp]; unfold StackWords.slot; dsimp; bv_omega
    rw [hspEq, spStart]
    have hge : (96 : BitVec 64).toNat ≤ (reg start.machine .rsp).toNat := by
      change 96 ≤ _; omega
    rw [BitVec.toNat_sub_of_le hge]
    change 0x401100 ≤ (reg start.machine .rsp).toNat - 96
    omega
  have hpreDs := Walked.prefix_of_interior inside
  have before := noReturn_of_noEntry closed0 hpreDs noEnt
  have closedM := closed_of_noEntry closed0 hpreDs noEnt
  have walkBefore : CallLegs.WalkReceipts l now ds now := .gap hpreDs noEnt
  obtain ⟨t1, ht1, nr1⟩ := before
  have mpBefore : MapperPops l ds now [] := ht1 ▸ (MapperPops.start ds).travel t1 nr1
  have mPath0 : AllocatorInterior l instrs now x
      (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) now x :=
    .entryState inside.physical.1 inside.physical.2
  exact .inMalloc saved mem opened child ready outerW live df clear enterM timesM enterPhys
    ag run only floorM cf.socketAbsent cf.zombies ⟨t1, ht1, nr1⟩ noEnt walkBefore mpBefore closedM
    mPath0 .start

private theorem replyAfter_cons (e : KernelState × Decision) (rs : List (KernelState × Decision))
    (s : KernelState) (d : Decision) :
    e :: replyAfter rs s d = replyAfter (e :: rs) s d := by
  cases d <;> rfl

/-- Advance the 3-phase `fopen` automaton by one physical step strictly before
    `fopen`'s outer RET. -/
private theorem FopenStage.step {l ds start outer a now x y d rs}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (hready : Fopen.TimerReady a)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (spStart : a.caller.rsp = reg start.machine .rsp)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (st : FopenStage l ds start outer a now x rs)
    (before : ¬ AllocatorRetDecision l outer x d)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    FopenStage l ds start outer a (now ++ [d]) y (replyAfter rs x.machine d) := by
  have ag := w.agrees inside
  have only := w.onlyTask inside
  have cf := w.callFacts inside
  cases st with
  | @toOpen k srcBare actual w4 vReq run shift steps sys req df noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by
        obtain ⟨_, _, rfl⟩ := shift
        change "fopen" ≠ "malloc" ∧ "fopen" ≠ "free"
        decide)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨kAct, times, rfl⟩ := shift
        have hEqW : w4 = vReq := by
          have h0 := openBlock4Step w4 (Fopen.input a.caller) []
          rw [h0] at sys; cases sys; rfl
        subst w4
        have hstep : (Fopen.block 4 Fn.fopen.b4 vReq kAct outer).step image =
            .kernel vReq kAct (.block "fopen" 4 5 outer) := openBlock4Step vReq kAct outer
        have hstore : kAct = x.machine.external := (running_relation ag run).store
        obtain ⟨z, next, ag', phase, regs', pending, num, kept⟩ := ag.run_call instrs run hstep Fopen.openSite input
        rw [go] at next; cases next
        have callAt : CallAt instrs.lifting l.tid vReq (Fn.fopen.ir place_fopen) "fopen" 4 5 outer
            (TimersExpired (Fopen.input a.caller)) y regs' x.machine.external :=
          ⟨ag', pending, num, kept, phase.onlyTask only, hstore ▸ times, phase⟩
        exact .pendingOpen callAt req df noEnt'
      · exact .toOpen run shift (.zero _) sys req df noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .toOpen run' shift' (.zero _) sys req df noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .toOpen run' shift' (.succ safe inst rest) sys req df noEnt'
      · exact .toOpen run' shift' (.succ safe inst rest) sys req df noEnt'
      · exact .toOpen run' shift' rest sys req df noEnt'
  | @pendingOpen vReq regs mCall call req df noEnt =>
    have notPub := notPublic_of_pending w inside call.pending
    have noEnt' := noEntry_step (d := d) noEnt notPub
    rcases call.pending.any call.agrees d with rej | ⟨rfl, same⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [rej] at go; contradiction
    · rw [same] at go; cases go
      exact .pendingOpen call req df noEnt'
    · -- Reply to `SYS_open` (replay `FopenTimerPublic.lean:50-134`).
      have expired : TimersExpired (Fopen.input a.caller) mCall := call.ready
      have held := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
      obtain ⟨b, stored⟩ := held.eq
      have init : Fopen.input a.caller = { a.caller.mem with backing := b } := stored
      have beforePh := call.phase.current.symm.trans call.pending.current
      have phase := call.phase
      obtain ⟨env⟩ := hready.resources
      obtain ⟨readyRoom⟩ := expiredRoom expired env
      obtain ⟨room⟩ := Fopen.kernelPhase readyRoom phase beforePh
      have fs : x.machine.external.fileSystem = a.caller.mem.fileSystem := by
        have same := congrArg KernelData.fileSystem phase.eq_tasks
        rw [same, (expiredFileFrame expired).1, init]
      have quiet : Musl.CallsReady (Fopen.input a.caller) := by
        rw [init]; exact ⟨hready.quiet.quiet, ⟨hready.quiet.kvm.files, hready.quiet.kvm.vms⟩, hready.quiet.noHandler⟩
      have kernel := Musl.CallsReady.phase phase (Musl.CallsReady.expiryKeeps.along expired quiet)
      obtain ⟨live, flag⟩ := Fopen.capture req call.number call.live
      obtain ⟨readyLk, rel⟩ := hready.lookup _ _ fs live room
      have all_ := OpenLookup.every readyLk rel room.noKvm
      have some_ := OpenLookup.someReply readyLk rel room.noKvm profileCpu
      have convert {value dst} (p : OpenLookup.Reply x.machine.external a.inode value dst) :
          OpenEntry.Returned x.machine.external a.token a.checkpoint a.tokenizer value dst :=
        OpenLookup.descriptors p room.available
      have number : callNumber regs = Files.Open.number := live.number
      obtain ⟨_, replies⟩ := Fopen.everyOfReplies call.agrees call.pending call.alone
        (fun ans => by
          rw [number]
          rcases all_ ans profileCpu with fail | ⟨raw, dst, post, ran⟩
          · exact .inl fail
          · exact .inr ⟨_, _, convert post, ran⟩)
        (by obtain ⟨ans, raw, dst, post, ran⟩ := some_; exact ⟨ans, raw, dst, convert post, number ▸ ran⟩)
        kernel.quiet (kernel.noHandler _ _)
      rcases replies answers with rej | ⟨rawValue, k, reply, scope, state, regs', resume⟩
      · rw [rej] at go; contradiction
      · cases resume.step.symm.trans go
        let event : Fopen.Event := (x.machine, .reply answers)
        have recorded : CallRecord.Completed l.tid 2 (Llama2c.word a.caller.args 7) rawValue event := by
          rcases all_ answers profileCpu with ⟨_, bad⟩ | ⟨value, dst, outcome, ran⟩
          · rw [← number] at bad
            have rej := call.pending.reply_input (K := instrs.knows) kernel.quiet bad
            rw [resume.step] at rej; contradiction
          · have effect := convert outcome
            have mem := Fopen.memory effect
            rw [← number] at ran
            obtain ⟨_, _, regsOut, res⟩ := call.pending.reply_memory_ok call.agrees kernel.quiet rfl ran
              ⟨mem.1, mem.2.1, mem.2.2.1, CodeKept.of_backing mem.2.2.2.1⟩ mem.2.2.2.2.1
              effect.noRestart Fopen.lookup (by rfl) Fopen.openAddr (kernel.noHandler _ _)
            cases Fopen.resumeValue res resume regsOut regs'
            have cpu := OpenLookup.cpu readyLk rel room.noKvm answers {} profileCpu
            rw [← number] at cpu
            have rec_ := Fopen.packetRecord call.pending kernel.quiet ran (cpu.trans ran) resume.step
              (by rw [live.number]; exact Fopen.openRecord live call.pending room answers)
            rw [live.number, live.path] at rec_; exact rec_
        have rec_ : Fopen.TimerReply a l.tid event rawValue y.machine.external :=
          ⟨recorded, ⟨_, expired, phase⟩, call.pending.current, ⟨k, reply, resume.store⟩⟩
        have mem : Fopen.ReplyMemory a.caller y.machine.external := by
          have after_ := resume.store.memory ((Fopen.memory reply).1.trans call.pending.current)
          have entered := phase.memory beforePh
          exact ⟨after_.1.trans ((Fopen.memory reply).2.2.2.2.2.trans (entered.1.trans expired.memory.1)),
            after_.2.trans ((Fopen.memory reply).2.2.2.1.trans (entered.2.trans expired.memory.2.1))⟩
        have r := Fopen.savedOnReply live regs'
        have ax : Llama2c.word scope 0 = rawValue := congrArg (Value.get 64) regs'.1
        have fields := Fopen.memory reply
        have kcur := fields.1.trans call.pending.current
        have flagOut := regs'.2 22 (by decide) (by decide) (by decide) (by decide)
        have clear : scope[22].get 1 = 0 := by rw [flagOut, flag, df]; exact hready.clear
        change FopenStage l ds start outer a (now ++ [.reply answers]) y [event]
        rcases reply with ⟨err, rawEq, _⟩ | ⟨rawEq, desc, _, _⟩
        · -- Denied open arm
          have bad := rawEq ▸ Musl.errorResult_result err
          obtain ⟨norm, footer, _, away⟩ := Fopen.geom hready.layout hready.errno r mem
          obtain ⟨o, kDen, uDen, nhsDen, retDen, uSafe1, uSafe2, abi, zero, dfDen, normFr, errno⟩ :=
            fopenDeniedNonHeap r norm (ax ▸ bad) footer hready.ret away []
          have df0 : o.values[22].get 1 = 0 := by rw [dfDen]; exact clear
          have run5 : Running y l.tid ((Fopen.block 5 Fn.fopen.b5 scope y.machine.external []).withStack
              ((Fopen.block 5 Fn.fopen.b5 scope y.machine.external []).stack ++ outer)) := resume.running
          exact .deniedTail run5 (.start _) nhsDen retDen ⟨uSafe1, uSafe2⟩ rec_ bad ax r abi zero df0
            normFr (ax ▸ errno) noEnt'
        · -- Accepted open arm: compose `fopenToChildBare` + `fdopenToMallocBare`
          have numFd : rawValue = Fopen.fd a.token := by rw [rawEq]; cases a.token <;> rfl
          have opened : DescriptorIs k a.kind.fd (.file a.inode) := by
            have id : a.kind.fd = (if a.token then 4 else 3) := by
              cases tag : a.token <;> simp [Fopen.Context.kind, tag, FileKind.fd]
            rw [id]; exact desc
          have descY := Fopen.phaseDescriptor resume.store kcur opened
          obtain ⟨norm, _, write, _⟩ := Fopen.geom hready.layout hready.errno r mem
          obtain ⟨inner, uCh, kCh, entCh, nhsCh, child, dirCh⟩ :=
            fopenToChildBare r norm (ax.trans numFd) write
          have clearIn : inner.args[22].get 1 = 0 := dirCh ▸ clear
          obtain ⟨readyFd, outerW⟩ := hready.allocate l.tid event scope y.machine.external inner
            (numFd ▸ rec_) r mem descY child clearIn
          obtain ⟨tFd, wM, uM0, kM, hkMpos, entFd0, entM0, nhsFd0, liveM, dfM⟩ :=
            fdopenToMallocBare readyFd.entry
          have nhsFd1 := nhsFd0.append [Fopen.childFrame]
          have hFdEq : tFd.withStack (tFd.stack ++ [Fopen.childFrame]) = uCh := by
            have h1 : Thread.enterFn image "__fdopen" inner.args inner.mem [Fopen.childFrame] =
                some (tFd.withStack (tFd.stack ++ [Fopen.childFrame])) := by
              rw [Thread.enterFn_stack (stack := []) [Fopen.childFrame], entFd0,
                Thread.enterFn_stack_eq entFd0]; rfl
            exact Option.some.inj (h1.symm.trans entCh)
          rw [hFdEq] at nhsFd1
          have entM1 : Thread.enterFn image "malloc" wM (OpenEntry.callMem inner true)
              [OpenEntry.calledFrame true, Fopen.childFrame] =
              some (uM0.withStack (uM0.stack ++ [Fopen.childFrame])) := by
            have fnM : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
              Image.ofList_func (code := code) namesNodup (e := ⟨Fn.malloc.fn, place_malloc⟩)
                (i := entries.findIdx (fun e => e.fn.name == "malloc")) rfl
            rw [Thread.enterFn_of_func fnM] at entM0 ⊢
            cases entM0; rfl
          have nhsAll := nhsCh.trans nhsFd1
          obtain ⟨kTot, hkTot⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kCh + kM ≠ 0)
          rw [hkTot] at nhsAll
          have run5 : Running y l.tid ((Fopen.block 5 Fn.fopen.b5 scope y.machine.external []).withStack
              ((Fopen.block 5 Fn.fopen.b5 scope y.machine.external []).stack ++ outer)) := resume.running
          exact .toMalloc run5 (.start _) nhsAll r mem (numFd ▸ rec_) child readyFd outerW liveM
            dfM clearIn entM1 noEnt'
    · rcases call.agrees.trigger_every file answers with rej | ⟨_, st, dl, tm, found, target, armed, next, _⟩
      · rw [rej] at go; contradiction
      rw [next] at go; cases go
      exact .pendingOpen (call.expired instrs (timersExpired_expiryKeeps _) tm found target armed) req df noEnt'
    · rw [vm_reject (engine_reap_noExternalZombie pid cf.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (cf.socketAbsent id))] at go; contradiction
    · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
  | deniedTail run shift steps ret uSafe reply bad ax saved abi zero df normFr errno noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨_, _, retAct⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        exact (before ⟨input, _, _, rfl, run, retAct⟩).elim
      · exact .deniedTail run shift (.zero _) ret uSafe reply bad ax saved abi zero df normFr errno noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .deniedTail run' shift' (.zero _) ret uSafe reply bad ax saved abi zero df normFr errno noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .deniedTail run' shift' (.succ safe inst rest) ret uSafe reply bad ax saved abi zero df normFr errno noEnt'
      · exact .deniedTail run' shift' (.succ safe inst rest) ret uSafe reply bad ax saved abi zero df normFr errno noEnt'
      · exact .deniedTail run' shift' rest ret uSafe reply bad ax saved abi zero df normFr errno noEnt'
  | toMalloc run shift steps saved mem opened child ready outerW live df clear enterM1 noEnt =>
    cases steps with
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .toMalloc run' shift' (.succ safe inst rest) saved mem opened child ready outerW live df clear enterM1 noEnt'
      · exact .toMalloc run' shift' (.succ safe inst rest) saved mem opened child ready outerW live df clear enterM1 noEnt'
      · cases rest with
        | zero =>
          have inside' : AllocatorInterior l instrs ds start outer (now ++ [.run input]) y :=
            inside.step before go
          exact enterMallocStage w inside' closed0 spStart floor run' shift' saved mem opened child
            ready outerW live df clear enterM1 noEnt'
        | succ safe' inst' rest' =>
          exact .toMalloc run' shift' (.succ safe' inst' rest') saved mem opened child ready outerW live df clear enterM1 noEnt'
  | @inMalloc mStart xM actualM e regs m inner wM uM rsM saved mem opened child ready outerW
      live df clear enterM timesM enterPhys agM runM onlyM floorM sockM zombM
      beforeM noEntM walkBefore mpBefore closedM mPath mLog =>
    let mOuter := OpenEntry.calledFrame true :: Fopen.childFrame :: outer
    by_cases hret : AllocatorRetDecision l mOuter x d
    · -- Nested `malloc(1264)` executes its first matching RET!
      obtain ⟨iM, uMRet, midM, rfl, runMRet, retM⟩ := hret
      let hc0 := (a.wrap inner).heap wM
      let hc : HeapCall := { hc0 with call := { hc0.call with mem := xM.machine.external } }
      have preM : (mallocSpec (FileHeap.rule l.tid)).pre hc wM xM.machine.external :=
        ⟨heapPre_timers (ready.heap wM live df) timesM, FileHeap.heapRule runM.current⟩
      have preMReply : (mallocSpec replyRule).pre hc wM xM.machine.external :=
        ⟨preM.1, Llama2c.heapReplyRule _⟩
      have rankedM := malloc_rankedReturn720 (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
        preM enterPhys agM runM onlyM floorM sockM zombM
      have postM := rankedM.native.post mPath mLog runMRet retM
      obtain ⟨traceM, J_m, hpM, keptM, ansM⟩ := postM
      have hp0_720 : HeapPost hc0 midM J_m 720 := heapPost_of_preTimers timesM hpM
      have hp0 : HeapPost hc0 midM J_m := by
        have depth := (ready.heap wM live df).stack.1
        have f := hp0_720.frame
        have larger := widen_frame (c := hc0) (small := 720) (large := stackScratch)
          (m := midM.store) (H := J_m) ⟨f.mappings, f.bytes, f.files, f.kernel⟩ depth (by decide)
        exact { hp0_720 with frame := ⟨larger.mappings, larger.bytes, larger.files, larger.kernel⟩ }
      have kept0 : BytesKept hc0.call.mem midM.store (a.wrap inner).H.allocs :=
        bytesKept_of_preTimers timesM keptM
      have curEqM : (OpenEntry.callMem inner true).current = xM.machine.external.current := by
        simpa using (congrArg KernelData.current (timers_rest timesM)).symm
      have trace0 : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule l.tid) rsM := by
        rw [curEqM]; exact traceM
      have pcM0 : hc0.call.ret = OpenEntry.calledPC true := Fdopen.mallocPC ready.entry live
      have pcM : hc.call.ret = OpenEntry.calledPC true :=
        ((timers_sameMem timesM).load _ _).trans pcM0
      have popM : Thread.ret image mOuter midM =
          .next (Fdopen.block 3 Fn.__fdopen.b3 midM.values midM.store (Fopen.childFrame :: outer)) := by
        dsimp only [mOuter, OpenEntry.calledFrame]
        rw [Thread.ret_call, hpM.returns.1, pcM, ite_eq_left (by decide),
          Thread.enter_of_func (OpenEntry.lookup true)]
        rfl
      obtain ⟨z', hgo, runEnd, agEnd⟩ := instrs.run_step (retM.step.trans popM) ag runMRet iM
      rw [go] at hgo; cases hgo
      obtain ⟨exEnd, atEnd⟩ := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
      obtain ⟨atEndPC, rspEnd, raxEnd, storeEnd⟩ := fdopenB3AtRet agEnd runEnd exEnd atEnd
      obtain ⟨exM, atM⟩ := interior_startPhysical mPath
      obtain ⟨atStartPC, rspStart, rdiStart⟩ := mallocEntryFacts enterPhys agM runM exM atM
      have spM : hc.call.rsp = reg (atPrefix l mStart) .rsp := by rw [atM]; exact rspStart
      have roomM : (reg (atPrefix l mStart) .rsp).toNat + 8 < 2 ^ 64 := by
        rw [← spM]
        have h := preM.1.ret.1.1
        change hc.call.rsp.toNat + 8 ≤ 2 ^ 47 at h
        omega
      have sizeM : (reg xM.machine .rdi).toNat = allocationBytes := by
        rw [← rdiStart, live.di]; rfl
      have savedM : Composition.Word (atPrefix l mStart) (reg (atPrefix l mStart) .rsp) 8 (OpenEntry.calledPC true).toNat := by
        rw [atM, ← rspStart]
        have rd := preM.1.ret.1
        have bound : hc.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
          have hspEq : hc.call.rsp = a.caller.rsp - 96 := by
            change Llama2c.word wM 4 = _
            rw [live.stack]; unfold StackWords.slot; rw [child.sp]; unfold StackWords.slot; dsimp; bv_omega
          rw [hspEq, spStart]
          have hge : (96 : BitVec 64).toNat ≤ (reg start.machine .rsp).toNat := by
            change 96 ≤ _; omega
          rw [BitVec.toNat_sub_of_le hge]
          change (reg start.machine .rsp).toNat - 96 + 8 ≤ AddressSpace.userAddressLimit
          omega
        exact ProvableZdr.Llama2c.Main.BuildTokenizerSampler.wordOfLoad rd (by decide) bound pcM
      have poppedM : poppedAt l mStart (now ++ [.run iM]) := by
        refine ⟨rspEnd.symm.trans (hpM.returns.2.1.trans (congrArg (· + 8) spM)), ?_⟩
        rw [atEndPC.rip, atM, ← rspStart]
        exact pcM.symm
      have boundM : AllocatorStackBound l instrs mStart xM mOuter :=
        malloc_stackBound (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
          preM enterPhys agM runM onlyM floorM sockM zombM
      have retCall : ReturnedCall l mStart (now ++ [.run iM]) (some allocationBytes) :=
        mapperReturnReceipt mPath boundM roomM atStartPC (by rw [atM]; exact sizeM) savedM exEnd atEndPC poppedM
      obtain ⟨mpEnd, closedEnd⟩ := physicalMapperPop preMReply enterPhys agM runM onlyM floorM sockM zombM
        mPath roomM sizeM mpBefore closedM retCall poppedM
      have reachM : MallocReach.certificate.InteriorPC l mStart xM mOuter :=
        MallocReach.interiorPC (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
          preM enterPhys agM runM onlyM floorM sockM zombM
      have wrapsM : WrapperIdentity 0x40639d l mStart xM mOuter :=
        MallocReach.wrapperIdentity (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
          preM enterPhys agM runM onlyM floorM sockM zombM
      have walkM := ProvableZdr.Llama2c.BuildTokenizer.Machine.tableWalkReceipts reachM wrapsM mPath retCall poppedM
      have mStartPreEnd : mStart <+: now ++ [.run iM] :=
        (Walked.prefix_of_interior mPath).trans (List.prefix_append _ _)
      have walkEnd : CallLegs.WalkReceipts l (now ++ [.run iM]) ds (now ++ [.run iM]) :=
        (walkBefore.extendFinish mStartPreEnd).append walkM
      have invStart : HeapInv (heapEnv l) (atPrefix l mStart).external a.H := by
        rw [atM]; exact envEq ▸ preM.1.inv
      have invEnd : HeapInv (heapEnv l) (atPrefix l (now ++ [.run iM])).external J_m := by
        rw [← storeEnd]; exact envEq ▸ hpM.inv
      have hszM : (Llama2c.word hc.call.args 7).toNat = allocationBytes := by
        change (Llama2c.word wM 7).toNat = allocationBytes
        rw [live.di]; rfl
      have ans0 : Llama2c.word midM.values 0 = 0 ∧ J_m.allocs = (a.wrap inner).H.allocs ∨
          NewAlloc (a.wrap inner).E midM.store (a.wrap inner).H J_m (Llama2c.word midM.values 0) allocationBytes :=
        hszM ▸ ansM
      obtain ⟨oFd, kFd, uFdRet, nhsFd, retFd, uSafe1, uSafe2, fdOut, valEqFd, finOrNull⟩ :=
        fdopenAfterMallocWithJ ready live trace0 hp0 kept0 ans0 []
      have endAt : Fdopen.EndAt (a.wrap inner) oFd J_m :=
        ⟨wM, midM, ⟨live, hp0, kept0⟩, valEqFd, finOrNull⟩
      have initAt : Fdopen.InitializedAt (a.wrap inner) midM oFd J_m := by
        refine ⟨valEqFd, fdOut.df, ?_⟩
        rcases finOrNull with fail | fin
        · exact .inl fail
        · exact .inr ⟨fin.owned, fin.allocs, fin.file, fin.memory⟩
      let R : MallocReceipts l ds a := {
        mStart := mStart, mEnd := now ++ [.run iM], J' := J_m, e := e, regs := regs, mOpen := m,
        inner := inner, wM := wM, midM := midM, rsM := rsM, nominalFd := oFd,
        saved := saved, mem := mem, opened := opened, child := child, ready := ready,
        outerW := outerW, live := live, dfM := df, hp0 := hp0_720, trace0 := trace0, kept0 := kept0,
        ans0 := ans0, storeEnd := storeEnd, before := beforeM, retCall := retCall,
        invStart := invStart, invEnd := invEnd, raxEnd := raxEnd, mpEnd := by simpa using mpEnd,
        closedEnd := closedEnd, walkEnd := walkEnd, fdOutcome := fdOut, endAt := endAt,
        initAt := initAt, valEqFd := valEqFd
      }
      have emptyNoEnt : OrdinaryTravel.NoEntry l R.mEnd (now ++ [.run iM]) := by
        intro e_ lo _ lt
        exact (Nat.not_lt_of_ge lo.length_le lt).elim
      have run3 : Running y l.tid ((Fdopen.block 3 Fn.__fdopen.b3 midM.values midM.store []).withStack
          ((Fdopen.block 3 Fn.__fdopen.b3 midM.values midM.store []).stack ++ (Fopen.childFrame :: outer))) := runEnd
      exact .afterMallocFdopen R run3 (.start _) nhsFd retFd ⟨uSafe1, uSafe2⟩
        (List.prefix_refl _) emptyNoEnt
    · -- Still inside nested `malloc(1264)`
      have mPath' := mPath.step hret go
      have mLog' := mLog.step d
      rw [inside.physical.2] at mLog'
      rw [← replyAfter_cons]
      exact .inMalloc saved mem opened child ready outerW live df clear enterM timesM enterPhys
        agM runM onlyM floorM sockM zombM beforeM noEntM walkBefore mpBefore closedM mPath' mLog'
  | afterMallocFdopen R run shift steps retFd uSafe mEndPre noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · -- `__fdopen` executes its RET back to `fopen` MapWeights.block 11!
        obtain ⟨kMid, fdTimers, retMid⟩ := shifted_returnedStore (w.runningLocal inside run) shift retFd
        let midActual : Fdopen.Out := { R.nominalFd with store := kMid }
        have fdPost : (Fdopen.timerSpec l.tid).post (a.wrap R.inner) midActual R.rsM :=
          ⟨R.nominalFd, R.fdOutcome, fdTimers, rfl⟩
        obtain ⟨footer, kernel, desc, abi, flag⟩ := Fopen.fdopenTimerFrame R.outerW R.ready fdPost
        have push := KeptBytes.store R.mOpen (Llama2c.word R.regs 4 - 8) Fopen.normPC
        obtain ⟨_, _, write, _⟩ := Fopen.geom hready.layout hready.errno R.saved R.mem
        have next := R.child.resume abi (push.writable write) outer
        obtain ⟨z', hgo, run11, _⟩ := instrs.run_step (retMid.step.trans next) ag run input
        rw [go] at hgo; cases hgo
        have run11' : Running y l.tid ((Fopen.block 11 Fn.fopen.b11 midActual.values midActual.store []).withStack
            ((Fopen.block 11 Fn.fopen.b11 midActual.values midActual.store []).stack ++ outer)) := run11
        have entry11 : Thread.enter image "fopen" 11 midActual.values midActual.store [] =
            some (Fopen.block 11 Fn.fopen.b11 midActual.values midActual.store []) := by
          rw [Thread.enter_of_func Fopen.lookup]; rfl
        have hok11 : WorldOk postWorld (Fopen.block 11 Fn.fopen.b11 midActual.values midActual.store []) :=
          world_enter postWorld_closed (f := "fopen") (b := 11) (s := []) (by decide) trivial entry11
        by_cases zero : Llama2c.word midActual.values 0 = 0
        · obtain ⟨r11, bp11⟩ := R.child.regs abi
          obtain ⟨wClose, ⟨_, _, path11⟩, reqClose, reqDf⟩ := Fopen.closeRequest r11 bp11 zero []
          obtain ⟨nhs11, _⟩ :=
            nonHeapSteps_of_stepsN_world postWorld_noHeap postWorld_closed postWorld_entry0 path11 hok11
          exact .afterMallocToClose R run11' (.start _) nhs11 fdTimers rfl zero footer kernel
            desc flag reqClose reqDf mEndPre' noEnt'
        · obtain ⟨o, done_, abi', valEq, storeEq⟩ := Fopen.fileReturn (R.child.regs abi).1 footer hready.ret zero
          obtain ⟨k11, u11, nhs11, ret11, hu11⟩ :=
            nonHeapSteps_of_execWithin_world postWorld_noHeap postWorld_closed postWorld_entry0 done_ hok11
          have df0 : o.values[22].get 1 = 0 := by
            rw [Direction.within (by decide) entry11 done_]; exact flag
          exact .afterMallocOpened R run11' (.start _) nhs11 ret11 (postWorld_noHeap _ _ hu11.1)
            fdTimers rfl zero abi' valEq df0 storeEq mEndPre' noEnt'
      · exact .afterMallocFdopen R run shift (.zero _) retFd uSafe mEndPre' noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .afterMallocFdopen R run' shift' (.zero _) retFd uSafe mEndPre' noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst (Fopen.childFrame :: outer)
      obtain ⟨notPub, hcases⟩ :=
        step_nonHeap_succ w inside run shift safe instOut (rest.append (Fopen.childFrame :: outer)) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .afterMallocFdopen R run' shift' (.succ safe inst rest) retFd uSafe mEndPre' noEnt'
      · exact .afterMallocFdopen R run' shift' (.succ safe inst rest) retFd uSafe mEndPre' noEnt'
      · exact .afterMallocFdopen R run' shift' rest retFd uSafe mEndPre' noEnt'
  | afterMallocOpened R run shift steps ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨_, _, retAct⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        exact (before ⟨input, _, _, rfl, run, retAct⟩).elim
      · exact .afterMallocOpened R run shift (.zero _) ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre' noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .afterMallocOpened R run' shift' (.zero _) ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre' noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .afterMallocOpened R run' shift' (.succ safe inst rest) ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre' noEnt'
      · exact .afterMallocOpened R run' shift' (.succ safe inst rest) ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre' noEnt'
      · exact .afterMallocOpened R run' shift' rest ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre' noEnt'
  | @afterMallocToClose k srcBare actual midActual wClose R run shift steps fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by
        obtain ⟨_, _, rfl⟩ := shift
        change "fopen" ≠ "malloc" ∧ "fopen" ≠ "free"
        decide)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨kAct, times, rfl⟩ := shift
        have hstep := Fopen.closeStep wClose kAct outer
        have hstore : kAct = x.machine.external := (running_relation ag run).store
        obtain ⟨z, next, ag', phase, regs', pending, num, kept⟩ := ag.run_call instrs run hstep Fopen.closeSite input
        rw [go] at next; cases next
        have callAt : CallAt instrs.lifting l.tid wClose (Fn.fopen.ir place_fopen) "fopen" 17 18 outer
            (TimersExpired midActual.store) y regs' x.machine.external :=
          ⟨ag', pending, num, kept, phase.onlyTask only, hstore ▸ times, phase⟩
        exact .afterMallocPendingClose R callAt fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
      · exact .afterMallocToClose R run shift (.zero _) fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .afterMallocToClose R run' shift' (.zero _) fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .afterMallocToClose R run' shift' (.succ safe inst rest) fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
      · exact .afterMallocToClose R run' shift' (.succ safe inst rest) fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
      · exact .afterMallocToClose R run' shift' rest fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
  | @afterMallocPendingClose midActual wClose regs mCall R call fdTimers sameMid zMid footer kernel
      desc dfFd reqClose reqDf mEndPre noEnt =>
    have notPub := notPublic_of_pending w inside call.pending
    have noEnt' := noEntry_step (d := d) noEnt notPub
    have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
    rcases call.pending.any call.agrees d with rej | ⟨rfl, same⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [rej] at go; contradiction
    · rw [same] at go; cases go
      exact .afterMallocPendingClose R call fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
    · -- Reply to cleanup `SYS_close` (replay `FopenTimerReturn.lean:65-91`).
      have expired : TimersExpired midActual.store mCall := call.ready
      have cur := call.phase.current.symm.trans call.pending.current
      have pre := Musl.CallsReady.phase call.phase (Musl.CallsReady.expiryKeeps.along expired kernel)
      have captured := reqClose.captured call.number call.live
      obtain ⟨table, entry_, file_, selected, slot_, found_, target⟩ := desc
      have dLive : DescriptorIs mCall (Fopen.fd a.token).toNat (.file a.inode) := a.fdEq ▸
        ⟨table, entry_, file_, (expiredSelection expired).1.trans selected, slot_,
          expiredRegular expired found_ target, target⟩
      have memPh := call.phase.memory cur
      have framePh := footer.ofMemory (memPh.1.trans expired.memory.1) (memPh.2.trans expired.memory.2.1)
      obtain ⟨_, replies⟩ := Fopen.cleanupEveryCount captured call.agrees call.pending call.alone
        (Fopen.phaseDescriptor call.phase cur dLive) pre.kvm pre.quiet (pre.noHandler _ _) framePh hready.ret
      rcases replies answers with rej | ⟨dst, scope, state, outcome, resume, erased, _, returnedDF, o, path_, returned, null_, storeEq⟩
      · rw [rej] at go; contradiction
      · cases resume.step.symm.trans go
        have entry18 : Thread.enter image "fopen" 18 scope y.machine.external [] =
            some (Fopen.block 18 Fn.fopen.b18 scope y.machine.external []) := by
          rw [Thread.enter_of_func Fopen.lookup]; rfl
        have clear18 : o.values[22].get 1 = 0 := by
          rw [Direction.within (by decide) entry18 path_, returnedDF,
            call.live 22 (by decide) (by decide), reqDf]
          exact dfFd
        have hok18 : WorldOk postWorld (Fopen.block 18 Fn.fopen.b18 scope y.machine.external []) :=
          world_enter postWorld_closed (f := "fopen") (b := 18) (s := []) (by decide) trivial entry18
        obtain ⟨k18, u18, nhs18, ret18, hu18⟩ :=
          nonHeapSteps_of_execWithin_world postWorld_noHeap postWorld_closed postWorld_entry0 path_ hok18
        let closeEv : Fopen.Event := (x.machine, .reply answers)
        have closed : Fopen.TimerClosed l.tid a.token closeEv midActual.store y.machine.external :=
          ⟨Fopen.closeCompleted captured call.pending pre.quiet pre.kvm outcome resume,
           ⟨mCall, expired, call.phase⟩,
           ⟨callArguments regs, dst, captured.arg, outcome, resume.store⟩, erased⟩
        have run18 : Running y l.tid ((Fopen.block 18 Fn.fopen.b18 scope y.machine.external []).withStack
            ((Fopen.block 18 Fn.fopen.b18 scope y.machine.external []).stack ++ outer)) := resume.running
        change FopenStage l ds start outer a (now ++ [.reply answers]) y (R.e :: R.rsM ++ [closeEv])
        exact .afterMallocClosed R run18 (.start _) nhs18 ret18 (postWorld_noHeap _ _ hu18.1)
          fdTimers sameMid zMid closed returned null_ clear18 storeEq mEndPre' noEnt'
    · rcases call.agrees.trigger_every file answers with rej | ⟨_, st, dl, tm, found, target, armed, next, _⟩
      · rw [rej] at go; contradiction
      rw [next] at go; cases go
      exact .afterMallocPendingClose R
        (call.expired instrs (timersExpired_expiryKeeps _) tm found target armed)
        fdTimers sameMid zMid footer kernel desc dfFd reqClose reqDf mEndPre' noEnt'
    · rw [vm_reject (engine_reap_noExternalZombie pid cf.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (cf.socketAbsent id))] at go; contradiction
    · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
  | afterMallocClosed R run shift steps ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre noEnt =>
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside run (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases reject_user_nonRun ag run only cf go with ⟨input, rfl⟩ | ⟨rfl, rfl⟩ | ⟨file, answers, rfl⟩
      · obtain ⟨_, _, retAct⟩ := shifted_returnedStore (w.runningLocal inside run) shift ret
        exact (before ⟨input, _, _, rfl, run, retAct⟩).elim
      · exact .afterMallocClosed R run shift (.zero _) ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre' noEnt'
      · obtain ⟨run', shift'⟩ := shifted_trigger ag run shift go
        exact .afterMallocClosed R run' shift' (.zero _) ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre' noEnt'
    | succ safe inst rest =>
      have instOut := Thread.step_append_next inst outer
      obtain ⟨notPub, hcases⟩ := step_nonHeap_succ w inside run shift safe instOut (rest.append outer) go
      have noEnt' := noEntry_step (d := d) noEnt notPub
      have mEndPre' := mEndPre.trans (List.prefix_append _ [d])
      rcases hcases with ⟨rfl, rfl, run', shift'⟩ | ⟨file, answers, rfl, run', shift'⟩ | ⟨input, actual', rfl, run', shift'⟩
      · exact .afterMallocClosed R run' shift' (.succ safe inst rest) ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre' noEnt'
      · exact .afterMallocClosed R run' shift' (.succ safe inst rest) ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre' noEnt'
      · exact .afterMallocClosed R run' shift' rest ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre' noEnt'

/-! ## 6. Main 3-phase `fopen` receipt discharge theorems -/

private theorem nativeReplies_start_inv_aux {l : Launch} {ds now rs}
    (log : NativeReplies l ds now rs) (h : now = ds) : rs = [] := by
  cases log with
  | start => rfl
  | step prior d =>
    have hlen := congrArg List.length h
    have hle := prior.prefix.length_le
    simp only [List.length_append, List.length_singleton] at hlen
    omega

private theorem nativeReplies_start_inv {l : Launch} {ds rs}
    (log : NativeReplies l ds ds rs) : rs = [] :=
  nativeReplies_start_inv_aux log rfl

private theorem nativeReplies_step_inv {l : Launch} {ds now d rs}
    (hpre : ds <+: now) (log : NativeReplies l ds (now ++ [d]) rs) :
    ∃ rsPrev, NativeReplies l ds now rsPrev ∧ rs = replyAfter rsPrev (atPrefix l now) d := by
  generalize h : now ++ [d] = target at log
  cases log with
  | start =>
    have hlen := congrArg List.length h
    have hle := hpre.length_le
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  | @step now' rsPrev prior d' =>
    have hlen : now.length = now'.length := by
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨rfl, htail⟩ := List.append_inj h hlen
    cases htail
    exact ⟨rsPrev, prior, rfl⟩

theorem fopenStage_of_interior {l ds start outer a args t0 now x rs}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter0 : Thread.enterFn image "fopen" args start.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (only0 : OnlyTask start.machine l.tid)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (log : NativeReplies l ds now rs) :
    FopenStage l ds start outer a now x rs := by
  have floorW : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have w : Walked fileInteriorClosure l ds start outer :=
    fopenWalked pre enter0 ag0 run0 only0 floorW sockets zombies
  have spStart : a.caller.rsp = reg start.machine .rsp := by
    change Llama2c.word a.caller.args 4 = _
    rw [← pre.1.1]; exact fopenEntrySp enter0 ag0 run0
  induction inside generalizing rs with
  | entryState _ _ =>
    obtain rfl := nativeReplies_start_inv log
    obtain ⟨tBare, w4, vReq, k, entBare, nhsBare, sysBare, req, df⟩ :=
      fopenRequestNonHeap pre.2.2.layout []
    have htEq : tBare.withStack (tBare.stack ++ outer) = t0 := by
      have h1 : Thread.enterFn image "fopen" a.caller.args a.caller.mem outer =
          some (tBare.withStack (tBare.stack ++ outer)) := by
        rw [Thread.enterFn_stack (stack := []) outer, entBare, Thread.enterFn_stack_eq entBare]; rfl
      rw [← pre.1.1, ← pre.1.2] at h1
      exact Option.some.inj (h1.symm.trans enter0)
    have emptyNoEnt : OrdinaryTravel.NoEntry l ds ds := by
      intro e lo _ lt; exact (Nat.not_lt_of_ge lo.length_le lt).elim
    exact .toOpen (htEq ▸ run0) (.start _) nhsBare sysBare req df emptyNoEnt
  | step prior before go ih =>
    obtain ⟨rsPrev, logPrev, rfl⟩ := nativeReplies_step_inv (Walked.prefix_of_interior prior) log
    have stPrev := ih logPrev
    rw [prior.physical.2]
    exact stPrev.step w prior pre.2.2 envEq closed0 spStart floor top before go

/-- Full 3-phase receipt discharge for `fopen` at its first matching outer RET
    `finish = (ds ++ q) ++ [.run i]`: produces the concrete post-malloc
    `HeapState` `J'`, `WalkReceipts l finish ds finish`, `heapCallsClosed l finish`,
    nested `ReturnedCall` / `MapperPops` / `HeapInv` / `raxEq`, and the exact
    `Fopen` timer outcome without any remaining receipt hypotheses. -/
theorem fopenWalkOutcome
    {l : Launch} {ds q : List Decision} {i : StepInputs}
    {start z y1 : VM.State image} {outer : List (Frame KernelData)}
    {a : Fopen.Context} {args : Values Value Reg.count}
    {t0 uRet : Thread KernelData} {out : Fopen.Out} {rs : List (KernelState × Decision)}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter0 : Thread.enterFn image "fopen" args start.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (only0 : OnlyTask start.machine l.tid)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet)
    (_go : (linuxUserVM image instrs.knows).step z (.run i) = .next y1 []) :
    ∃ J', FopenWalkOutcome l ds ((ds ++ q) ++ [.run i]) a out rs J' := by
  have floorW : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have w : Walked fileInteriorClosure l ds start outer :=
    fopenWalked pre enter0 ag0 run0 only0 floorW sockets zombies
  have st := fopenStage_of_interior pre enter0 ag0 run0 only0 envEq closed0 floor top sockets zombies inside log
  have locZ : ExpiryLocal image.code uRet.cursor.body := w.runningLocal inside runZ
  have hRetStk : uRet.stack = outer := retZ.choose_spec.2.2.1
  cases st with
  | toOpen run shift steps sys _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      obtain ⟨kAct, _, rfl⟩ := shift
      exact (not_returnThread_of_kernel (openBlock4Step _ kAct outer) retZ).elim
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | pendingOpen call _ _ _ =>
    cases call.pending.position.symm.trans runZ.position
  | deniedTail run shift steps ret uSafe reply bad ax saved abi zero df normFr errno noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEntEnd := noEntry_step (d := .run i) noEnt notPub
      have hpreEnd : ds <+: (ds ++ q) ++ [.run i] :=
        (Walked.prefix_of_interior inside).trans (List.prefix_append _ _)
      obtain ⟨kEnd, expEnd, retAct⟩ := shifted_returnedStore locZ shift ret
      obtain rfl := returnThread_unique retZ retAct
      exact ⟨a.H, .denied (.gap hpreEnd noEntEnd) (closed_of_noEntry closed0 hpreEnd noEntEnd)
        (noReturn_of_noEntry closed0 hpreEnd noEntEnd) abi df reply bad ax saved zero normFr errno expEnd rfl⟩
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | toMalloc run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | @inMalloc mStart xM actualM _ _ _ inner wM _ _ _ _ _ _ ready _ live df _ _ timesM enterPhys
      agM runM onlyM floorM sockM zombM _ _ _ _ _ mPath _ =>
    let mOuter := OpenEntry.calledFrame true :: Fopen.childFrame :: outer
    let hc0 := (a.wrap inner).heap wM
    let hc : HeapCall := { hc0 with call := { hc0.call with mem := xM.machine.external } }
    have preM : (mallocSpec (FileHeap.rule l.tid)).pre hc wM xM.machine.external :=
      ⟨heapPre_timers (ready.heap wM live df) timesM, FileHeap.heapRule runM.current⟩
    have walkM := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies (FileHeap.rule l.tid)))
      (by decide) (fun _ _ _ h => ⟨h.1.sys.ready.quiet, h.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current, FileHeap.rule l.tid, fun _ _ p => p.1⟩)
      (fun _ _ _ _ h => h.elim) l mStart xM mOuter hc wM actualM preM enterPhys agM runM onlyM floorM sockM zombM
    obtain ⟨im, htid, houter, _, hws⟩ := walkM
    obtain ⟨wsM, _⟩ := hws mPath
    cases wsM with
    | user _ runM' _ _ _ _ _ callers =>
      rw [htid] at runM'
      obtain rfl := runZ.thread_eq runM'
      have hlen := callers_length_le callers
      rw [houter, hRetStk] at hlen
      simp only [mOuter, List.length_cons] at hlen
      omega
    | pending _ _ callM _ _ _ _ =>
      rw [htid] at callM
      cases callM.pending.position.symm.trans runZ.position
  | afterMallocFdopen R run shift _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    obtain ⟨_, _, hEq⟩ := shift
    have hlen := congrArg (fun t : Thread KernelData => t.stack.length) hEq
    rw [hRetStk] at hlen
    simp only [Thread.withStore, Thread.withStack, List.length_append, List.length_cons] at hlen
    omega
  | afterMallocOpened R run shift steps ret uSafe fdTimers sameMid nz abi valEq df storeEq mEndPre noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEntEnd := noEntry_step (d := .run i) noEnt notPub
      have mEndPreEnd : R.mEnd <+: (ds ++ q) ++ [.run i] := mEndPre.trans (List.prefix_append _ _)
      have walkRec : CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) :=
        (R.walkEnd.extendFinish mEndPreEnd).append (.gap mEndPreEnd noEntEnd)
      have closedEnd := closed_of_noEntry R.closedEnd mEndPreEnd noEntEnd
      obtain ⟨t2, ht2, nr2⟩ := noReturn_of_noEntry R.closedEnd mEndPreEnd noEntEnd
      have pays : MapperPops l ds ((ds ++ q) ++ [.run i]) [allocationBytes] :=
        ht2 ▸ R.mpEnd.travel t2 nr2
      obtain ⟨kEnd, expEnd, retAct⟩ := shifted_returnedStore locZ shift ret
      obtain rfl := returnThread_unique retZ retAct
      have h1 := congrArg (fun o : Fdopen.Out => Llama2c.word o.values 0) sameMid
      have raxEq := (valEq.trans (h1.trans R.valEqFd.symm)).trans R.raxEnd
      exact ⟨R.J', .opened R.mStart R.mEnd R.J' walkRec closedEnd R.before R.retCall ⟨t2, ht2, nr2⟩
        R.invStart R.invEnd raxEq pays abi df R.opened R.saved R.child R.fdOutcome R.endAt
        fdTimers sameMid nz valEq (storeEq ▸ expEnd) rfl⟩
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | afterMallocToClose R run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      obtain ⟨kAct, _, rfl⟩ := shift
      exact (not_returnThread_of_kernel (Fopen.closeStep _ kAct outer) retZ).elim
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | afterMallocPendingClose R call _ _ _ _ _ _ _ _ _ _ _ =>
    cases call.pending.position.symm.trans runZ.position
  | afterMallocClosed R run shift steps ret uSafe fdTimers sameMid zMid closed abi zero df storeEq mEndPre noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      have noEntEnd := noEntry_step (d := .run i) noEnt notPub
      have mEndPreEnd : R.mEnd <+: (ds ++ q) ++ [.run i] := mEndPre.trans (List.prefix_append _ _)
      have walkRec : CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) :=
        (R.walkEnd.extendFinish mEndPreEnd).append (.gap mEndPreEnd noEntEnd)
      have closedEnd := closed_of_noEntry R.closedEnd mEndPreEnd noEntEnd
      obtain ⟨t2, ht2, nr2⟩ := noReturn_of_noEntry R.closedEnd mEndPreEnd noEntEnd
      have pays : MapperPops l ds ((ds ++ q) ++ [.run i]) [allocationBytes] :=
        ht2 ▸ R.mpEnd.travel t2 nr2
      obtain ⟨kEnd, expEnd, retAct⟩ := shifted_returnedStore locZ shift ret
      obtain rfl := returnThread_unique retZ retAct
      have h1 := congrArg (fun o : Fdopen.Out => Llama2c.word o.values 0) sameMid
      have raxEq := ((zero.trans zMid.symm).trans (h1.trans R.valEqFd.symm)).trans R.raxEnd
      exact ⟨R.J', .failed R.mStart R.mEnd R.J' walkRec closedEnd R.before R.retCall ⟨t2, ht2, nr2⟩
        R.invStart R.invEnd raxEq pays abi df R.opened R.saved R.child R.fdOutcome R.endAt
        fdTimers sameMid zMid closed zero (storeEq ▸ expEnd) rfl⟩
    | succ _ inst _ =>
      exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim

/-- Projection of `fopenWalkOutcome`: `WalkReceipts` across the entire `fopen`
    call `ds → (ds ++ q) ++ [.run i]`. -/
theorem fopenWalkReceipts
    {l : Launch} {ds q : List Decision} {i : StepInputs}
    {start z y1 : VM.State image} {outer : List (Frame KernelData)}
    {a : Fopen.Context} {args : Values Value Reg.count}
    {t0 uRet : Thread KernelData} {out : Fopen.Out} {rs : List (KernelState × Decision)}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter0 : Thread.enterFn image "fopen" args start.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (only0 : OnlyTask start.machine l.tid)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ q) z)
    (log : NativeReplies l ds (ds ++ q) rs)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y1 []) :
    CallLegs.WalkReceipts l ((ds ++ q) ++ [.run i]) ds ((ds ++ q) ++ [.run i]) := by
  obtain ⟨_, h⟩ := fopenWalkOutcome pre enter0 ag0 run0 only0 envEq closed0 floor top sockets zombies
    inside log runZ retZ go
  match h with
  | .denied (walkRec := walkRec) .. => exact walkRec
  | .opened (walkRec := walkRec) .. => exact walkRec
  | .failed (walkRec := walkRec) .. => exact walkRec

/-! ## 6. Interior `SiteFacts`, `retOutside`, and `FileMalloc` extraction for `fopen` -/

private theorem nativeReplies_exists_aux (l : Launch) (ds cur p : List Decision)
    {acc : List (KernelState × Decision)} (h : NativeReplies l ds cur acc) :
    ∃ acc', NativeReplies l ds (cur ++ p) acc' := by
  induction p generalizing cur acc with
  | nil => exact ⟨acc, by simpa using h⟩
  | cons d rest ih =>
    obtain ⟨acc', h'⟩ := ih (cur ++ [d]) (h.step d)
    exact ⟨acc', by simpa [List.append_assoc] using h'⟩

theorem nativeReplies_exists (l : Launch) (ds p : List Decision) :
    ∃ rs, NativeReplies l ds (ds ++ p) rs :=
  nativeReplies_exists_aux l ds ds p .start

private theorem siteFacts_of_user {l ds start outer now x u}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (run : Running x l.tid u) (notMalloc : u.fn ≠ "malloc") :
    SiteFacts l now := by
  have hpc := (w.interiorPC inside).2 run
  apply siteFactsOfOrdinary
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hpc.2.2.2.2.1 notMalloc
  · exact hpc.1
  · exact hpc.2.1

private theorem siteFacts_of_pending {l ds start outer now x f site cont stk regs}
    (w : Walked fileInteriorClosure l ds start outer)
    (inside : AllocatorInterior l instrs ds start outer now x)
    (pend : PendingCall x l.tid f site cont stk regs) :
    SiteFacts l now := by
  cases loc : w.location inside with
  | user run _ => cases pend.position.symm.trans run.position
  | pending _ _ _ kpc =>
    have hk : (atPrefix l now).RIP = Machine.syscallEntry :=
      (congrArg (fun s : KernelState => s.RIP) inside.physical.2).trans kpc
    apply siteFactsOfOrdinary
    intro p hp
    change (atPrefix l now).RIP ≠ p
    rw [hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide

private theorem shifted_fn {t : Thread KernelData} {s : List (Frame KernelData)} {actual : Thread KernelData}
    (h : Shifted (t.withStack (t.stack ++ s)) actual) : actual.fn = t.fn := by
  obtain ⟨_, _, rfl⟩ := h; rfl

private theorem nonHeapSteps_not_malloc {k : Nat} {t u : Thread KernelData}
    (h : NonHeapSteps k t u) (hu : u.fn ≠ "malloc") : t.fn ≠ "malloc" := by
  cases h with
  | zero => exact hu
  | succ safe _ _ => exact safe.1

private theorem currentProcess_timers {k k' : KernelData} (h : TimersExpired k k') :
    k'.currentProcess? = k.currentProcess? := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem currentProcess_kept {k k' : KernelData} {ws} (h : KeptBytes k k' ws) :
    k'.currentProcess? = k.currentProcess? := by
  obtain ⟨_, rfl⟩ := h.eq; rfl

private theorem currentProcess_ds_to_mStart {l : Launch} {a : Fopen.Context} {e : Fopen.Event}
    {regs : Regs} {m : KernelData} {inner : Call} {kM : KernelData}
    (opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
    (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
    (timesM : TimersExpired (OpenEntry.callMem inner true) kM) :
    kM.currentProcess? = a.caller.mem.currentProcess? := by
  obtain ⟨stB, expB, phB⟩ := opened.before
  obtain ⟨kR, retR, phA⟩ := opened.result
  have curStB : stB.current = some l.tid := phB.current.symm.trans opened.current
  have hmemR := Fopen.memory retR
  have curKR : kR.current = some l.tid := hmemR.1.trans opened.current
  have hp1 : kM.currentProcess? = (OpenEntry.callMem inner true).currentProcess? :=
    currentProcess_timers timesM
  have hp2 : (OpenEntry.callMem inner true).currentProcess? = inner.mem.currentProcess? :=
    currentProcess_kept (StackWords.save_kept inner (OpenEntry.callSpills inner true) inner.mem)
  have hp3 : inner.mem.currentProcess? = m.currentProcess? := by
    rw [child.mem]
    exact (currentProcess_kept (KeptBytes.store _ _ _)).trans (currentProcess_kept (KeptBytes.store _ _ _))
  have hp4 : m.currentProcess? = kR.currentProcess? := (Llama2c.Calls.phaseSame phA curKR).2.2
  have hp5 : kR.currentProcess? = e.1.external.currentProcess? := by
    unfold KernelData.currentProcess? KernelData.currentTask? KernelData.task? KernelData.process?
    rw [hmemR.1, hmemR.2.1, hmemR.2.2.2.2.1]
  have hp6 : e.1.external.currentProcess? = stB.currentProcess? := (Llama2c.Calls.phaseSame phB curStB).2.2
  have hp7 : stB.currentProcess? = (Fopen.input a.caller).currentProcess? := currentProcess_timers expB
  have hp8 : (Fopen.input a.caller).currentProcess? = a.caller.mem.currentProcess? :=
    currentProcess_kept (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
  exact hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans (hp6.trans (hp7.trans hp8))))))

private theorem limitAfterTimers_local {k k' : KernelData} (times : TimersExpired k k')
    (limit : CurrentDataLimit k) : CurrentDataLimit k' := by
  induction times with
  | refl => exact limit
  | expire _ _ _ _ _ ih => exact ih limit

/-- Every interior state of `fopen` satisfies `SiteFacts l (ds ++ p)`: outside
    nested `malloc(1264)` it never hits a public entry PC, and inside nested
    `malloc(1264)` `MallocReach` + `checkpointWrapperSite` discharge repeated
    wrapper entries. -/
theorem fopen_interior_siteFacts
    {l : Launch} {ds p : List Decision}
    {start y : VM.State image} {outer : List (Frame KernelData)}
    {a : Fopen.Context} {args : Values Value Reg.count} {t0 : Thread KernelData}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter0 : Thread.enterFn image "fopen" args start.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (only0 : OnlyTask start.machine l.tid)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (heap0 : HeapAt l ds a.H)
    (noEnt0 : OrdinaryTravel.NoEntry l [] ds)
    (limit0 : CurrentDataLimit (atPrefix l ds).external)
    (imageBound : (firstHeap l).dataBase ≤ 3)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ p) y) :
    SiteFacts l (ds ++ p) := by
  have floorW : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have w : Walked fileInteriorClosure l ds start outer :=
    fopenWalked pre enter0 ag0 run0 only0 floorW sockets zombies
  obtain ⟨rs, log⟩ := nativeReplies_exists l ds p
  have st := fopenStage_of_interior pre enter0 ag0 run0 only0 envEq closed0 floor top sockets zombies inside log
  cases st with
  | toOpen run shift steps _ _ _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps (by change "fopen" ≠ "malloc"; decide))
  | pendingOpen call _ _ _ =>
    exact siteFacts_of_pending w inside call.pending
  | deniedTail run shift steps _ uSafe _ _ _ _ _ _ _ _ _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps uSafe.1)
  | toMalloc run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    cases steps with
    | succ safe _ _ => exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact safe.1)
  | @inMalloc mStart xM actualM _ _ _ inner wM _ _ _ _ opened child ready _ live df _ _ timesM enterPhys
      agM runM onlyM floorM sockM zombM beforeM noEntM _ _ _ mPath _ =>
    let mOuter := OpenEntry.calledFrame true :: Fopen.childFrame :: outer
    let hc0 := (a.wrap inner).heap wM
    let hc : HeapCall := { hc0 with call := { hc0.call with mem := xM.machine.external } }
    have preM : (mallocSpec (FileHeap.rule l.tid)).pre hc wM xM.machine.external :=
      ⟨heapPre_timers (ready.heap wM live df) timesM, FileHeap.heapRule runM.current⟩
    have allPC : MallocReach.certificate.InteriorPC l mStart xM mOuter :=
      MallocReach.interiorPC (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
        preM enterPhys agM runM onlyM floorM sockM zombM
    have wraps : WrapperIdentity 0x40639d l mStart xM mOuter :=
      MallocReach.wrapperIdentity (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
        preM enterPhys agM runM onlyM floorM sockM zombM
    rcases MallocReach.classify allPC mPath with ⟨u, _, _, pcU⟩ | off
    · have wrapper := wraps mPath pcU
      have arg := checkpointWrapperArgument mPath agM runM onlyM wrapper.history
      obtain ⟨exM, atM⟩ := interior_startPhysical mPath
      obtain ⟨_, rspStart, rdiStart⟩ := mallocEntryFacts enterPhys agM runM exM atM
      have sizeNow : (reg (atPrefix l (ds ++ p)) .rdi).toNat = 1264 := by
        rw [inside.physical.2, arg, ← rdiStart, live.di]; rfl
      obtain ⟨t1, ht1, nr1⟩ := beforeM
      have heapM : HeapAt l mStart a.H := by
        obtain ⟨fixed, k, hist⟩ := heap0.history
        exact ⟨atM ▸ envEq ▸ preM.1.inv, heap0.base, fixed, k, ht1 ▸ hist.travel t1 nr1⟩
      have dsPreM : ds <+: mStart := ht1 ▸ List.prefix_append ds t1
      have noEntAll : OrdinaryTravel.NoEntry l [] mStart := by
        intro e _ he hlt
        by_cases hltDs : e.length < ds.length
        · exact noEnt0 e List.nil_prefix (List.prefix_of_prefix_length_le he dsPreM (Nat.le_of_lt hltDs)) hltDs
        · exact noEntM e (List.prefix_of_prefix_length_le dsPreM he (Nat.le_of_not_gt hltDs)) he hlt
      have boundM : AllocatorStackBound l instrs mStart xM mOuter :=
        malloc_stackBound (FileHeap.rule l.tid) l mStart xM mOuter hc wM actualM
          preM enterPhys agM runM onlyM floorM sockM zombM
      have roomM : (reg (atPrefix l mStart) .rsp).toNat + 8 < 2 ^ 64 := by
        rw [atM, ← rspStart]
        have h := preM.1.ret.1.1
        change (Llama2c.word wM 4).toNat + 8 ≤ 2 ^ 47 at h
        omega
      have unpaid := checkpointUnpaid mPath noEntAll boundM roomM (fun path' pub' => by
        rcases MallocReach.classify allPC path' with ⟨_, _, _, pc'⟩ | off'
        · exact (wraps path' pc').rsp
        · exact (MallocReach.noPublic off' pub').elim)
      have hprocEq : (atPrefix l mStart).external.currentProcess? = (atPrefix l ds).external.currentProcess? := by
        rw [atM, (interior_startPhysical inside).2, pre.1.2]
        exact currentProcess_ds_to_mStart opened child timesM
      have limitM : CurrentDataLimit (atPrefix l mStart).external := limit0.of_currentProcess hprocEq
      exact checkpointWrapperSite heapM (Walked.prefix_of_interior mPath) wrapper unpaid pcU sizeNow
        imageBound (limitAfterTimers_local wrapper.timers limitM)
    · exact MallocReach.ordinarySites off
  | afterMallocFdopen _ run shift steps _ uSafe _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps uSafe.1)
  | afterMallocOpened _ run shift steps _ uSafe _ _ _ _ _ _ _ _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps uSafe.1)
  | afterMallocToClose _ run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps (by change "fopen" ≠ "malloc"; decide))
  | afterMallocPendingClose _ call _ _ _ _ _ _ _ _ _ _ _ =>
    exact siteFacts_of_pending w inside call.pending
  | afterMallocClosed _ run shift steps _ uSafe _ _ _ _ _ _ _ _ _ _ =>
    exact siteFacts_of_user w inside run (by rw [shifted_fn shift]; exact nonHeapSteps_not_malloc steps uSafe.1)

/-- At `fopen`'s matching outer RET, the trace is outside any open heap call and
    not at a public heap entry. -/
theorem fopen_retOutside
    {l : Launch} {ds p : List Decision}
    {start z : VM.State image} {outer : List (Frame KernelData)}
    {a : Fopen.Context} {args : Values Value Reg.count}
    {t0 uRet : Thread KernelData} {out : Fopen.Out}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter0 : Thread.enterFn image "fopen" args start.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t0)
    (only0 : OnlyTask start.machine l.tid)
    (envEq : a.E = heapEnv l)
    (closed0 : heapCallsClosed l ds)
    (floor : 0x401100 + 96 ≤ (reg start.machine .rsp).toNat)
    (top : (reg start.machine .rsp).toNat ≤ AddressSpace.userAddressLimit)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (inside : AllocatorInterior l instrs ds start outer (ds ++ p) z)
    (runZ : Running z l.tid uRet)
    (retZ : ReturnThread image outer out uRet) :
    OrdinaryTravel.OutsideHeap l (ds ++ p) ∧ ¬ OrdinaryTravel.HeapEntry l (ds ++ p) := by
  have floorW : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have w : Walked fileInteriorClosure l ds start outer :=
    fopenWalked pre enter0 ag0 run0 only0 floorW sockets zombies
  obtain ⟨rs, log⟩ := nativeReplies_exists l ds p
  have st := fopenStage_of_interior pre enter0 ag0 run0 only0 envEq closed0 floor top sockets zombies inside log
  have locZ : ExpiryLocal image.code uRet.cursor.body := w.runningLocal inside runZ
  have hRetStk : uRet.stack = outer := retZ.choose_spec.2.2.1
  cases st with
  | toOpen run shift steps _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      obtain ⟨kAct, _, rfl⟩ := shift
      exact (not_returnThread_of_kernel (openBlock4Step _ kAct outer) retZ).elim
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | pendingOpen call _ _ _ => cases call.pending.position.symm.trans runZ.position
  | deniedTail run shift steps _ uSafe _ _ _ _ _ _ _ _ _ noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      exact ⟨closed_of_noEntry closed0 (Walked.prefix_of_interior inside) noEnt, notPub⟩
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | toMalloc run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | @inMalloc mStart xM actualM _ _ _ inner wM _ _ _ _ _ _ ready _ live df _ _ timesM enterPhys
      agM runM onlyM floorM sockM zombM _ _ _ _ _ mPath _ =>
    let mOuter := OpenEntry.calledFrame true :: Fopen.childFrame :: outer
    let hc0 := (a.wrap inner).heap wM
    let hc : HeapCall := { hc0 with call := { hc0.call with mem := xM.machine.external } }
    have preM : (mallocSpec (FileHeap.rule l.tid)).pre hc wM xM.machine.external :=
      ⟨heapPre_timers (ready.heap wM live df) timesM, FileHeap.heapRule runM.current⟩
    have walkM := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies (FileHeap.rule l.tid)))
      (by decide) (fun _ _ _ h => ⟨h.1.sys.ready.quiet, h.1.sys.ready.kvm⟩)
      (fun c => ⟨c.call.mem.current, FileHeap.rule l.tid, fun _ _ p => p.1⟩)
      (fun _ _ _ _ h => h.elim) l mStart xM mOuter hc wM actualM preM enterPhys agM runM onlyM floorM sockM zombM
    obtain ⟨im, htid, houter, _, hws⟩ := walkM
    obtain ⟨wsM, _⟩ := hws mPath
    cases wsM with
    | user _ runM' _ _ _ _ _ callers =>
      rw [htid] at runM'; obtain rfl := runZ.thread_eq runM'
      have hlen := callers_length_le callers; rw [houter, hRetStk] at hlen
      simp only [mOuter, List.length_cons] at hlen; omega
    | pending _ _ callM _ _ _ _ => rw [htid] at callM; cases callM.pending.position.symm.trans runZ.position
  | afterMallocFdopen R run shift _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run; obtain ⟨_, _, hEq⟩ := shift
    have hlen := congrArg (fun t : Thread KernelData => t.stack.length) hEq
    rw [hRetStk] at hlen; simp only [Thread.withStore, Thread.withStack, List.length_append, List.length_cons] at hlen; omega
  | afterMallocOpened R run shift steps _ uSafe _ _ _ _ _ _ _ mEndPre noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      exact ⟨closed_of_noEntry R.closedEnd mEndPre noEnt, notPub⟩
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | afterMallocToClose _ run shift steps _ _ _ _ _ _ _ _ _ _ _ =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero => obtain ⟨kAct, _, rfl⟩ := shift; exact (not_returnThread_of_kernel (Fopen.closeStep _ kAct outer) retZ).elim
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim
  | afterMallocPendingClose _ call _ _ _ _ _ _ _ _ _ _ _ => cases call.pending.position.symm.trans runZ.position
  | afterMallocClosed R run shift steps _ uSafe _ _ _ _ _ _ _ _ mEndPre noEnt =>
    obtain rfl := runZ.thread_eq run
    cases steps with
    | zero =>
      have notPub := notPublic_of_user w inside runZ (by obtain ⟨_, _, rfl⟩ := shift; exact uSafe)
      exact ⟨closed_of_noEntry R.closedEnd mEndPre noEnt, notPub⟩
    | succ _ inst _ => exact (not_returnThread_of_shifted_next locZ inst shift retZ).elim

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenInterior
