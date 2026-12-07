import ProvableZdr.Gate.Contracts.Coverage.PhaseKept
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

/-! # What a kernel decision does to PID 1's user context

`CtxFrame s u` describes an accepted step that is not a PID-1 instruction: PID 1's saved context is
kept (`PhaseKept`) or is the live context a switch parked, and if PID 1 runs user code afterwards its
program counter and direction flag come from a context the source held: the live one, a parked one,
or a pending or blocked call completed with a return value.

Two consumers read it. `Pid1Ctx.of_frame` carries the `pid1Ctx` field across the step, and
`GateArrival.of_frame` classifies PID 1's program counter after the step for
`GateTransferCoverage`: unchanged, or the continuation of a measured `SYSCALL`. -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- A user context of PID 1 that the kernel state holds: live, parked, or a saved call completed
with some return value. -/
def Source (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  (Control.selected s ∧ ctx = Machine.ThreadContext.capture s) ∨
  (∃ task, s.external.task? pid1 = some task ∧ task.phase = .parked ctx) ∨
  ∃ task entry v, s.external.task? pid1 = some task ∧ Carries task.phase entry ∧
    ctx = entry.complete v

structure CtxFrame (s u : KernelState) : Prop where
  /-- PID 1's task keeps its saved context, or a switch parked the live one. -/
  task : ∀ new, u.external.task? pid1 = some new → ∃ old, s.external.task? pid1 = some old ∧
    (PhaseKept old.phase new.phase ∨
      (Control.selected s ∧ new.phase = .parked (Machine.ThreadContext.capture s)))
  /-- PID 1's live program counter and direction flag come from a context the source held. -/
  live : Control.selected u → ∃ ctx, Source s ctx ∧ u.RIP = ctx.RIP ∧ u.RFLAGS.DF = ctx.RFLAGS.DF

/-- A context the source held has DF clear. -/
theorem Source.df {s : KernelState} {ctx : Machine.ThreadContext} (old : Pid1Ctx s)
    (held : Source s ctx) : ctx.RFLAGS.DF = 0 := by
  rcases held with ⟨selected, rfl⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩
  · exact old.df selected
  · exact (old.parked found phase).2
  · obtain ⟨_, _, _, _, df⟩ := MeasuredEntry.of_carries (old.2 task found) carries
    exact df v

/-- The `pid1Ctx` field across a framed step. -/
theorem Pid1Ctx.of_frame {h : List Edge} {s u : KernelState} (old : Pid1Ctx s)
    (reached : Reached installed h s) (frame : CtxFrame s u) (send : SendWaitNumber u.external) : Pid1Ctx u := by
  refine ⟨?_, ?_⟩
  · intro selected
    obtain ⟨ctx, held, _, df⟩ := frame.live selected
    exact df.trans (held.df old)
  · intro task found
    obtain ⟨prev, was, kept | ⟨selected, parked⟩⟩ := frame.task task found
    · exact (old.2 prev was).of_kept kept (fun e it blocked => send e it ⟨task, found, blocked⟩)
    · rw [parked]
      exact ⟨.inl ⟨h, s, reached, selected, rfl⟩, old.df selected⟩

/-- A step that leaves PID 1's task lookup, the selected task and the processor as they were. -/
theorem CtxFrame.of_same {s u : KernelState} (task : u.external.task? pid1 = s.external.task? pid1)
    (current : u.external.current = s.external.current)
    (cpu : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s) : CtxFrame s u := by
  refine ⟨fun new found => ⟨new, by rw [← task]; exact found, .inl (.refl _)⟩, ?_⟩
  intro selected
  have before : Control.selected s := by
    unfold Control.selected at selected ⊢
    rw [current, task] at selected
    exact selected
  have rip : u.RIP = s.RIP := congrArg Machine.ThreadContext.RIP cpu
  have flags : u.RFLAGS = s.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cpu
  refine ⟨_, .inl ⟨before, rfl⟩, rip, ?_⟩
  show u.RFLAGS.DF = s.RFLAGS.DF
  rw [flags]

private theorem continuation_listed :
    syscallPCs.all (fun p => savedContinuation (BitVec.add p 2).toNat) = true := by decide +kernel

/-- The return point of a measured call is a saved continuation of the release. -/
theorem MeasuredEntry.continuation {entry : SyscallEntry} (measured : MeasuredEntry entry) :
    savedContinuation entry.returnPoint.rip.toNat = true := by
  obtain ⟨pc, ret, regs, _, _⟩ := measured
  rw [ret]
  exact List.all_eq_true.mp continuation_listed pc regs.site

private theorem scrubContext_cases {s : KernelState} {ctx : Machine.ThreadContext}
    (found : Control.scrubContext s = some ctx) :
    (Control.selected s ∧ ctx = Machine.ThreadContext.capture s) ∨
      ∃ task, s.external.task? pid1 = some task ∧ task.phase = .parked ctx := by
  cases lookup : s.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at found
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : s.external.current = some pid1
      · left
        have live := Control.activeContext (s := s) current (by simp [lookup, phase, Task.Phase.isUser])
        exact ⟨⟨current, by simp [lookup, phase, Task.Phase.isUser]⟩,
          (Option.some.inj (live.symm.trans found)).symm⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at found
    | parked saved =>
      right
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using found
      exact ⟨task, rfl, eq ▸ phase⟩
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at found

private theorem scrubContext_parked {s : KernelState} {task : Task} {ctx : Machine.ThreadContext}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .parked ctx) :
    Control.scrubContext s = some ctx := by
  simp [Control.scrubContext, found, phase, bind, Option.bind, pure]

/-- A context the source held is where PID 1 already was, or the return point of a measured call. -/
private theorem Source.arrival {s : KernelState} {ctx : Machine.ThreadContext} (old : Pid1Ctx s)
    (held : Source s ctx) :
    parentAt s ctx.RIP ∨ savedContinuation ctx.RIP.toNat = true := by
  rcases held with ⟨selected, rfl⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩
  · exact .inl ⟨_, Control.activeContext selected.1 selected.2, rfl⟩
  · exact .inl ⟨ctx, scrubContext_parked found phase, rfl⟩
  · exact .inr (MeasuredEntry.of_carries (old.2 task found) carries).continuation

/-- No PID-1 instruction runs on an edge whose decision is not a run. -/
theorem parentInstruction_nonrun {e : Edge} (quiet : ∀ i, e.decision ≠ .run i) :
    parentInstruction e = none := by
  cases decision : e.decision <;> simp only [parentInstruction, decision]
  exact (quiet _ decision).elim

/-- No PID-1 instruction runs on an edge whose source does not have PID 1 running user code. -/
theorem parentInstruction_unselected {e : Edge} (idle : ¬ Control.selected e.before) :
    parentInstruction e = none := by
  cases decision : e.decision <;> simp only [parentInstruction, decision]
  split
  · rename_i running
    refine (idle ?_).elim
    simpa [Control.selected] using running
  · rfl

/-- A visible destination of a kernel context frame comes from the old PC or a saved continuation. -/
theorem CtxFrame.arrival {s u : KernelState} {target : BitVec 64} (frame : CtxFrame s u)
    (old : Pid1Ctx s) (arrived : parentAt u target) :
    parentAt s target ∨ savedContinuation target.toNat = true := by
  have classify {ctx : Machine.ThreadContext} (held : Source s ctx) (pc : ctx.RIP = target) :
      parentAt s target ∨ savedContinuation target.toNat = true := pc ▸ held.arrival old
  obtain ⟨ctx, found, pc⟩ := arrived
  rcases scrubContext_cases found with ⟨selected, rfl⟩ | ⟨task, lookup, phase⟩
  · obtain ⟨held, source, rip, _⟩ := frame.live selected
    exact classify source (rip.symm.trans pc)
  · obtain ⟨prev, was, kept | ⟨selected, parked⟩⟩ := frame.task task lookup
    · rw [phase] at kept
      rcases kept with same | ⟨entry, v, carries, rfl⟩
      · exact classify (.inr (.inl ⟨prev, was, same⟩)) pc
      · exact classify (.inr (.inr ⟨prev, entry, v, was, carries, rfl⟩)) pc
    · have eq : ctx = Machine.ThreadContext.capture s :=
        Task.Phase.parked.inj (phase.symm.trans parked)
      exact classify (.inl ⟨selected, eq⟩) pc

/-- PID 1's program counter after a framed peer step is a classified gate arrival. -/
theorem GateArrival.of_frame {e : Edge} {target : BitVec 64} (old : Pid1Ctx e.before)
    (frame : CtxFrame e.before e.after) (idle : parentInstruction e = none)
    (arrived : parentAt e.after target) : GateArrival e target :=
  (frame.arrival old arrived).elim (.idle idle) .continuation

end ProvableZdr.Gate.Proof.Coverage
