import ProvableZdr.Gate.Contracts.Receive.AttestDrawTaskTable
import ProvableZdr.Gate.Contracts.CallSetup.UserReturnContext
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup

/-- The first getrandom reply goes through a value-returning Linux handler,
including errors selected by the environment. Recover its actual result at
the engine's completion, which excludes a blocked getrandom disposition. -/
theorem attest_draw_handler_result {h s w u answers es c}
    (inv : Invariant installed h s w) (step : Engine.step P s (.reply answers) = .next u es)
    (called : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 318) :
    ∃ out value, Syscalls.execute s.external 318 c.args answers (Engine.cpuInfo P) = .ok out ∧
      out.outcome = .returns value ∧ Engine.completeSyscall P s pid1 out = .next u es := by
  obtain ⟨out,ran,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step called pid
  rw [nr] at ran
  have lookup : Syscalls.catalog.lookup 318 = some (Syscalls.Handler.returning fun raw =>
      Syscalls.growingStacks (Syscalls.Getrandom.execute (Syscalls.Getrandom.Arguments.decode raw))) := rfl
  obtain ⟨value,_,_,_,_,returns,_,_⟩ := Files.dispatch_return lookup ran
  exact ⟨out,value,ran,returns,complete⟩

/-- A successful getrandom reply restores the saved user context with its return value. -/
theorem attest_draw_resume_context {h s w z es answers} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (nr : Engine.syscallNumber p.entry.context = 318) (step : Engine.step P s (.reply answers) = .next z es) :
    Control.selected z ∧ ∃ value, Machine.ThreadContext.capture z = Engine.returnFromSyscall p.entry value := by
  let draw : Edge := ⟨s,.reply answers,z,es⟩
  obtain ⟨result,call⟩ : ∃ result, draw.call = some
      ⟨pid1,(Engine.syscallNumber p.entry.context).toNat,Engine.syscallArguments p.entry.context,result⟩ := by
    simp [draw,Edge.call,p.selected,pending]
  obtain ⟨out,value,ran,returned,complete⟩ := attest_draw_handler_result inv step call rfl (by rw [nr]; rfl)
  simp only [Engine.completeSyscall,returned,Rseq.guardTransition] at complete
  split at complete <;> try contradiction
  -- lean-x86: a returned restart code ends at one of two gaps.
  split at complete
  · exact absurd complete ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases next : out.kernel.pendingSyscall? pid1 with
  | none => simp [next] at complete
  | some q =>
    simp only [next] at complete
    have before : s.external.task? pid1 = some p.task := Option.get_mem p.present
    obtain ⟨sameTask,sameEntry⟩ := attest_getrandom_pending_eq ran p q
    let resumed := Engine.resumeSyscall {s with external := out.kernel} q (Engine.returnFromSyscall q.entry value)
    have found : resumed.external.task? pid1 = some {q.task with phase := .user} := by
      simp [resumed,Engine.resumeSyscall,task?_setTask]
    have quiet : ({q.task with phase := .user} : Task).signalPending = false := by
      change q.task.signalPending = false
      rw [sameTask]
      exact inv.endpoint.pid1Quiet.not_pending before
    change Engine.deliverSignals P resumed pid1 out.events = .next z es at complete
    simp only [Engine.deliverSignals,found,quiet,Bool.false_eq_true,ite_false] at complete
    obtain ⟨current,phases,cpu⟩ := user_return_context complete
    have phase : (z.external.task? pid1).map Task.phase = some .user := by rw [phases,found]; rfl
    obtain ⟨t,lookup,user⟩ := Option.map_eq_some_iff.mp phase
    have saved : Machine.ThreadContext.capture z = Engine.returnFromSyscall p.entry value := by
      rw [cpu,←sameEntry]
      rfl
    exact ⟨⟨current.trans q.selected,by simp [lookup,user,Task.Phase.isUser]⟩,value,saved⟩

/-- A completed getrandom handler preserves the return PC and saved RBP. -/
theorem attest_draw_resume {h s w z es answers} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (nr : Engine.syscallNumber p.entry.context = 318) (step : Engine.step P s (.reply answers) = .next z es) :
    Control.selected z ∧ z.RIP = p.entry.returnPoint.rip ∧ z.regValue .rbp = p.entry.context.get .rbp := by
  obtain ⟨active,value,saved⟩ := attest_draw_resume_context inv p pending nr step
  refine ⟨active,congrArg Machine.ThreadContext.RIP saved,?_⟩
  have reg := congrArg (fun ctx : Machine.ThreadContext => ctx.get .rbp) saved
  change z.regValue .rbp = (p.entry.context.set .rax value).get .rbp at reg
  rw [reg]
  simp [Machine.ThreadContext.get,Machine.ThreadContext.set]
  rw [Vector.getElem_set_ne _ _ (by decide)]

end ProvableZdr.Gate.Proof.Receive
