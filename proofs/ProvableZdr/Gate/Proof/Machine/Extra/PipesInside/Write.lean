import ProvableZdr.Gate.Proof.Machine.Extra.PipesInside.Read
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferWrite

/-! # `PipesInside` across the pipe writes

A write pass stores back the pipe it read from its own table entry, after `cachedPages` updates,
`recyclePages`, `push` and `merge` (`PipesInside.readers_*`). The other steps of the pass keep the
pipe table. -/

namespace ProvableZdr.Gate.Proof.Extra.PreservesInside
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames

private theorem rets_bind {α β : Type} {I : α → Prop} {P : β → Prop} {a : SysM α} {f : α → SysM β}
    (first : Rets I a) (then_ : ∀ x, I x → Rets P (f x)) : Rets P (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, left, right⟩ := Walk.run_bind_ok ran
  exact then_ x (first left) right

private theorem forIn_preserves {α β : Type} {I : β → Prop} (xs : List α)
    (f : α → β → SysM (ForInStep β)) (initial : β) (init : I initial)
    (each : ∀ x ∈ xs, ∀ b, I b → Rets (fun next => I next.value) (f x b)) :
    Rets I (forIn xs initial f) := by
  induction xs generalizing initial with
  | nil => exact Rets.ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine rets_bind (each x List.mem_cons_self initial init) ?_
    intro step valid
    cases step with
    | done b => exact Rets.ret valid
    | yield b => exact ih b valid fun y hy => each y (List.mem_cons_of_mem x hy)

set_option maxHeartbeats 2000000 in
open ProvableZdr.Gate.FrameProofs in
/-- The chunk loop keeps the pass's pipe value inside the model, and `setPipe` stores it. -/
private theorem passTail (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) (p : Pipe)
    (failure : Option (Nat × Errno × Nat)) (zero : p.externalReaders = 0) :
    ∀ {ctx last : Context} {out},
      (PipePass.passTail file opened id bufs count written first p failure).run ctx = .ok (out,last) →
      PreservesInside ctx.kernel last.kernel := by
  intro ctx last out ran
  unfold PipePass.passTail at ran
  obtain ⟨st, mid, loop, rest⟩ := Walk.run_bind_ok ran
  have updated : st.2.1.externalReaders = 0 := by
    refine forIn_preserves _ _ _ (I := fun s => s.2.1.externalReaders = 0) zero ?_ loop
    rintro ⟨size, index⟩ mem ⟨remaining, q, placed, stopped⟩ qv
    dsimp only at qv
    intro c l next step
    dsimp only at step
    generalize (Option.filter (fun (x : Nat × Errno × Nat) => x.1 == index) failure).map Prod.snd = chosen at step
    split at step
    · split at step <;> cases step
      exact qv
    · cases merge : first && p.mergeLength count != 0 && index == 0 with
      | true =>
        simp only [merge, ↓reduceIte] at step
        obtain ⟨someBytes, _, gather, finish⟩ := Walk.run_bind_ok step
        cases someBytes with
        | none =>
          dsimp only at finish
          split at finish <;> cases finish
          exact qv
        | some bytes =>
          dsimp only at finish
          split at finish <;> cases finish
          first | exact qv | exact (PipesInside.readers_merge _ _).trans qv
      | false =>
        simp only [merge, Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨someBytes, _, gather, finish⟩ := Walk.run_bind_ok step
        cases someBytes with
        | none =>
          dsimp only at finish
          split at finish <;> cases finish
          exact qv
        | some bytes =>
          dsimp only at finish
          split at finish <;> cases finish
          first | exact qv | exact (PipesInside.readers_merge _ _).trans qv
  have before : mid.kernel = ctx.kernel := by
    apply reads_forIn _ _ _ _ loop
    intro x b
    repeat' first | peel_jp | use_jp | (with_reducible exact reads_readBuffers _ _ _) | reads_step
  rcases st with ⟨remaining, q, placed, stopped⟩
  obtain ⟨_, installed, put, rest⟩ := Walk.run_bind_ok rest
  have table := Sub.KfFields.SinkRead.setPipe_run put
  have after : PipesSame installed.kernel last.kernel :=
    Sub.KfFields.SinkRead.from_run (R := PipesSame) (by repeat' hwalk) rest
  intro inside
  apply PipesInside.congr after
  rw [table, before]
  exact inside.insert updated

private def AfterAnswers (k : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out}, ctx.kernel = k → op.run ctx = .ok (out,last) → PipesInside last.kernel

private theorem AfterAnswers.bind {α : Type} {k} {op : SysM α} {f : α → SysM Outcome}
    (reads : ProvableZdr.Gate.Proof.Walk.Reads op) (next : ∀ x, AfterAnswers k (f x)) :
    AfterAnswers k (op >>= f) := by
  intro ctx last out same ran
  obtain ⟨x, mid, old, rest⟩ := Walk.run_bind_ok ran
  exact next x ((reads old).trans same) rest

private theorem AfterAnswers.stop {k} (why : Stop) : AfterAnswers k (throw why) := by
  rintro _ _ _ _ ⟨⟩

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

set_option maxHeartbeats 2500000 in
open ProvableZdr.Gate.FrameProofs in
/-- A fresh or resumed write pass keeps every pipe inside the model, including after SIGPIPE, a
short or faulted copy, or a block. -/
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (count written : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (WritePass file opened id bufs count written first).run ctx = .ok (out, last)) :
    PreservesInside ctx.kernel last.kernel := by
  intro inside
  change (PipePass.writePassChoice file opened id bufs count written first).run ctx = .ok (out, last) at ran
  rw [PipePass.writePassChoice_eq] at ran
  unfold PipePass.writePass at ran
  obtain ⟨p, input, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨inputEq, found⟩ := Sub.KfFields.SinkRead.pipeOf_run got
  subst input
  have step := Transfers.run_get_bind rest
  dsimp only at step
  split at step
  · obtain ⟨tid, a, current, step⟩ := Walk.run_bind_ok step
    obtain ⟨task, b, selected, step⟩ := Walk.run_bind_ok step
    obtain ⟨sent, sc, signal, step⟩ := Walk.run_bind_ok step
    have aeq := ProvableZdr.Gate.Proof.Walk.Reads.current current
    have beq := ProvableZdr.Gate.Proof.Walk.Reads.task selected
    have same := (Sub.KfFields.SinkRWSend.rp_tkill tid task _ signal (beq.trans aeq ▸ ready)).2
    have after : PipesSame sc.kernel last.kernel :=
      Sub.KfFields.SinkRead.from_run (R := PipesSame) (by repeat' hwalk) step
    exact inside.congr (Eq.trans after (same.trans (congrArg KernelData.pipes (beq.trans aeq))))
  · have tail (failure) :
        AfterAnswers ctx.kernel (PipePass.passTail file opened id bufs count written first p failure) := by
      intro start stop v equal ran
      exact passTail file opened id bufs count written first p failure (inside id p found) ran
        (by rw [equal]; exact inside)
    have choice (n : Nat) : ProvableZdr.Gate.Proof.Walk.Reads (Syscalls.Pipe.WriteChoice.read n) := by
      unfold Syscalls.Pipe.WriteChoice.read peekAnswers
      repeat' first
        | with_reducible exact reads_discard ProvableZdr.Gate.Proof.Walk.Reads.answer
        | reads_step
    suffices parsed : AfterAnswers ctx.kernel _ from parsed rfl step
    repeat' first
      | with_reducible exact tail _
      | with_reducible refine AfterAnswers.bind (choice _) (fun _ => ?_)
      | use_jp
      | peel_jp
      | with_reducible refine AfterAnswers.bind ProvableZdr.Gate.Proof.Walk.Reads.getState (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind ProvableZdr.Gate.Proof.Walk.Reads.answer (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (ProvableZdr.Gate.Proof.Walk.Reads.ret _) (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (ProvableZdr.Gate.Proof.Walk.Reads.stop _) (fun _ => ?_)
      | with_reducible refine AfterAnswers.bind (reads_discard ProvableZdr.Gate.Proof.Walk.Reads.answer) (fun _ => ?_)
      | with_reducible exact AfterAnswers.stop _
      | split

theorem resumeWrite (file : OpenFileId) (bufs : List UserBuffer) (count done : Nat)
    {ctx last : Context} {out : Outcome} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.resumeWrite file bufs count done).run ctx = .ok (out, last)) :
    PreservesInside ctx.kernel last.kernel := by
  obtain ⟨_, _, _, _, run⟩ := Sub.KfFields.SinkResumeRead.getPipe_bind ran
  exact writePass _ _ _ _ _ _ false ready run

theorem write (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr count : BitVec 64)
    {ctx last : Context} {out : Outcome} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.write file opened id addr count).run ctx = .ok (out, last)) :
    PreservesInside ctx.kernel last.kernel := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact Pre.refl _
  · exact writePass _ _ _ _ _ _ true ready ran

theorem vector (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr : BitVec 64)
    (count : BitVec 32) (writing : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.vector file opened id addr count writing).run ctx = .ok (out, last)) :
    PreservesInside ctx.kernel last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨result, mid, get, rest⟩ := Walk.run_bind_ok ran
  have equal := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs addr count.toNat get
  rw [← equal] at ready ⊢
  cases result with
  | failed _ | empty => cases rest; exact Pre.refl _
  | imported iter =>
    cases writing with
    | true => exact writePass _ _ _ _ _ _ true ready rest
    | false => exact readIterator _ _ _ _ _ rest

end ProvableZdr.Gate.Proof.Extra.PreservesInside
