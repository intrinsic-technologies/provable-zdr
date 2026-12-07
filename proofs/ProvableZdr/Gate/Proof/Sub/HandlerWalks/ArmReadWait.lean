import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Contracts.Attempt

/-- The read method resolved this particular descriptor to a pipe. -/
private def isPipeFd (fd : Nat) (k : KernelData) : Prop :=
  ∀ table desc opened, k.currentFileTable? = some table → table.descriptors.get? fd = some desc →
    k.openFiles.openFiles.get? desc.openFileId = some opened → ∃ id, opened.target = .pipe id

private theorem readParked {raw : RawArguments} {ctx last : Context} (pipe : isPipeFd (raw.arg1.setWidth 32).toNat ctx.kernel)
    (ran : (Read.execute (.decode raw)).run ctx = .ok (.blocked,last)) :
    ∃ fd, ChildFds.PipeReadParked ctx.kernel last.kernel fd := by
  unfold Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,space,d,mid,tableAt,fd,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (Transfers.checkedRead _ _ _ _ test).trans same
  obtain ⟨id,target⟩ := pipe table d.entry d.openFile tableAt (fd ▸ d.descriptorPresent) d.openFilePresent
  cases access with
  | error err => cases method
  | ok access =>
    change (FileOperations.read d space raw.arg2 raw.arg3 access).run start = .ok (.blocked,last) at method
    unfold FileOperations.read at method
    split at method <;> first
      | exact ⟨_,kernel ▸ ChildFds.pipe_read_parked _ _ _ _ _ method⟩
      | (rename_i alt; rw [target] at alt; contradiction)
      | contradiction

theorem armReplyWait {h s w answers u es c f id t en wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (zero : c.nr = 0)
    (fd : (Edge.mk s (.reply answers) u es).callFile c = some f) (kind : f.target = .pipe id)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked en wait) :
    ∃ file, ChildFds.PipeReadOf wait file := by
  obtain ⟨r,ran,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call who
  obtain ⟨ref,_,_,_,_⟩ := Contracts.Attempt.call_reply rfl call
  have selected := ref.selected.trans (congrArg some who)
  have pipe : isPipeFd (c.args.arg1.setWidth 32).toNat s.external := by
    have row := (Contracts.Attempt.ref_task ref).1
    have cur : s.external.currentTask? = some ref.task := by
      change s.external.current.bind s.external.task? = some ref.task
      rw [show s.external.current = some c.tid from ref.selected]; exact row
    intro table d g tableAt slot opened
    have tab : s.external.fileTable? ref.task.fileTable = some table := by
      simpa only [KernelData.currentFileTable?,cur,Option.bind_some] using tableAt
    have got : (Edge.mk s (.reply answers) u es).callFile c = some g := by
      simp only [Edge.callFile,descriptorFile?,Option.bind_eq_bind,row,tab,slot,opened,Option.bind_some]
    cases Option.some.inj (got.symm.trans fd)
    exact ⟨id,kind⟩
  rw [zero] at ran
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have parent : KernelData.PendingSyscall s.external pid1 := who ▸ ref
  obtain ⟨handled,restore,exec⟩ := Handlers.read ready mi.sockets (ChildCases.callerTargets mi parent) ran
  obtain ⟨old,row,ph⟩ := (KernelFrame.completion (handled.ready ready) restore finish).rows.waits
    pid1 en wait ⟨_,found,phase⟩
  have blocked : r.outcome = .blocked := by
    cases out : r.outcome with
    | blocked => rfl
    | returns v =>
      have none : r.kernel.pendingSyscall? pid1 = none := by
        cases pending : r.kernel.pendingSyscall? pid1 with
        | none => rfl
        | some ref =>
          obtain ⟨_,atTask,pendingPhase⟩ := pendingSyscall_lookup ref
          cases Option.some.inj (atTask.symm.trans row)
          rw [ph] at pendingPhase
          contradiction
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,none] at finish
      split at finish <;> try contradiction
      -- A returned restart code is one of two gaps, neither continues the run.
      split at finish <;> first | contradiction | exact absurd finish ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,ph,Task.exitWork] at finish
      split at finish <;> contradiction
    | restores ctx fp => exact (restore ctx fp out).elim
    | executes ep sp => exact (exec ep sp out).elim
  obtain ⟨start,last,⟨tables,pipe⟩,body,kernel⟩ := blocked_catalog_body_at
    (op := fun raw => Read.execute (.decode raw)) (isPipeFd (c.args.arg1.setWidth 32).toNat) pipe
    (fun k id a n perm kind keep => by unfold StackGrowth.grow; split <;> exact keep) rfl ran blocked
  obtain ⟨file,tid,task,entry,reason,cur,_,_,read,update⟩ := readParked pipe body
  cases Option.some.inj (cur.symm.trans (tables.current.trans selected))
  rw [kernel,update,task?_setTask,ite_eq_left rfl] at row
  cases row
  cases ph
  exact ⟨file,read⟩

theorem armRetryWait {s u : KernelState} {answers es old entry reason next en wait file}
    (mi : MachineInv s) (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (found : s.external.task? pid1 = some old) (phase : old.phase = .blocked entry reason)
    (pipe : ChildFds.PipeReadOf reason file) (after : u.external.task? pid1 = some next)
    (blocked : next.phase = .blocked en wait) : ChildFds.PipeReadOf wait file := by
  obtain ⟨g,m,t,saved,held,_,post,got,was,_,trace,_⟩ := (KernelFrame.resume mi step).trace
  cases Option.some.inj (got.symm.trans found)
  cases was.symm.trans phase
  exact (ChildFds.retryTrace_pipe_read pipe trace
    (by simpa only [KernelData.task?,post.tasks] using after) blocked).2.1

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
