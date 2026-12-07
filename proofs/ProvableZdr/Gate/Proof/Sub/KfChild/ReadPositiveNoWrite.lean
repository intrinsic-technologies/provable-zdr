import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! `ReadPositive`, unfolded: a PID-1 marker read of positive count on a nonempty pipe returns at
least one byte, on both reply and resume edges. The premise `noWrite` says that PID 1's blocked
read is not a pipe write (`Extra.KernelStop.pid1_read_not_pipe_write`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser

/-- A nonempty queue is a present pipe with a buffer. -/
theorem queued_pipe {s : KernelState} {id : PipeId} (queued : Llama2c.pipeBytes s id ≠ []) :
    ∃ q, s.external.pipe? id = some q ∧ q.isEmpty = false := by
  unfold Llama2c.pipeBytes at queued
  cases hq : s.external.pipe? id with
  | none => simp [hq] at queued
  | some q =>
    refine ⟨q,rfl,?_⟩
    cases hb : q.buffers with
    | nil => simp [hq,hb] at queued
    | cons _ _ => simp [LinuxUser.Pipe.isEmpty,hb]

/-- The core: `read_positive` from the source's carried facts. -/
theorem read_positive_core {h : List Edge} {w : Cursor} (e : Edge) (id : PipeId) (bytes : ByteArray)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (stop : Extra.KernelStop h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (marker : Contracts.Attempt.MarkerRead e id bytes)
    (queued : Llama2c.pipeBytes e.before id ≠ [])
    (noWrite : ∀ t en wt, e.before.external.task? pid1 = some t → t.phase = .blocked en wt →
      (Engine.syscallNumber en.context).toNat = 0 →
      (∀ f b n d, wt ≠ .pipeWrite f b n d) ∧ (∀ f bs n d, wt ≠ .pipeWritev f bs n d)) :
    bytes.size ≠ 0 := by
  obtain ⟨c,file,seen,pid,number,positive,opened,pipe,ret⟩ := marker
  have count := Contracts.Attempt.returned_count ret
  obtain ⟨q,found,nonempty⟩ := queued_pipe queued
  have ne : c.result ≠ some 0 := by
    cases Contracts.Reply.parent_dispatch inv seen pid step with
    | reply answers ref r dec source nr args handler completed =>
      obtain ⟨s,d,u,es⟩ := e
      dsimp only at dec
      subst dec
      exact reply_result_ne_zero inv mi seen pid number positive opened pipe found nonempty source nr args
        handler completed
    | resume answers t entry wait r dec source blocked nr _ handler kernel _ =>
      obtain ⟨s,d,u,es⟩ := e
      dsimp only at dec
      subst dec
      exact resume_result_ne_zero mi stop noWrite seen number opened pipe found nonempty source blocked nr
        handler kernel
  intro zero
  apply ne
  rw [count,zero]
  rfl

/-- **`ReadPositive`, with the pipe-write exclusion as a premise.** A PID-1 marker read of
positive count on a nonempty pipe returns at least one byte. -/
theorem read_positive_of_noWrite {h : List Edge} {w : Cursor} (e : Edge) (id : PipeId) (bytes : ByteArray)
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (marker : Contracts.Attempt.MarkerRead e id bytes)
    (queued : Llama2c.pipeBytes e.before id ≠ [])
    (noWrite : ∀ t en wt, e.before.external.task? pid1 = some t → t.phase = .blocked en wt →
      (Engine.syscallNumber en.context).toNat = 0 →
      (∀ f b n d, wt ≠ .pipeWrite f b n d) ∧ (∀ f bs n d, wt ≠ .pipeWritev f bs n d)) :
    bytes.size ≠ 0 :=
  read_positive_core e id bytes inv inv.machineInv inv.sourceFacts.extra.stop step marker queued noWrite

end ProvableZdr.Gate.Proof.Sub.KfChild
