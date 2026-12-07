import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteSignal

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Fatal SIGPIPE commits the lone child thread to exit. The open description
and KVM tables survive this stage, before the child's exit stages run. -/
theorem pipe_writer_fatal {k : KernelData} {tid t p entry file} (lookup : k.task? tid = some t)
    (phase : t.phase = .syscall entry) (solo : k.threadsInOrder t.process = [(tid,t)]) (files : PipeFiles file k)
    (status : ExitStatus) :
    let u := VM.startGroupExitMembers k t.process p status (k.threadsInOrder t.process)
    PipeFiles file u ∧ (u.task? tid).any (·.exitWork.isNone) = false := by
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun key _ => !(k.task? key).any (fun (x : Task) => x.process == t.process)}
  let actual := p.groupExit.getD status
  let marked := filtered.modifyProcess t.process fun g => {g with groupExit := some actual}
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := t) (t := tid) (member := t) (show marked.threadsInOrder t.process = _ from solo) (~~~t.blockedSignals)
  let work : Task.ExitWork := ⟨actual,.cleanup,none,t.heldWait,false⟩
  let update := fun task : Task => Rseq.clear {task with phase := .exiting work, pendingSignals := []}
  let staged := marked.modifyTask tid update
  have row : staged.task? tid = some (update t) := by
    change (marked.modifyTask tid update).task? tid = _
    rw [task?_modifyTask,ite_eq_left rfl,show marked.task? tid = _ from lookup]; rfl
  have good : (staged.task? tid).any (·.exitWork.isNone) = false := by rw [row]; rfl
  have framed : let v := Exit.beginThread marked tid t actual false
      v.openFiles = k.openFiles ∧ v.drivers.kvm = k.drivers.kvm ∧ (v.task? tid).any (·.exitWork.isNone) = false := by
    unfold Exit.beginThread
    simp only [Id.run,Task.exitWork,phase,Option.isSome_none,Bool.false_eq_true,ite_false,noWake]
    split <;> exact ⟨rfl,rfl,good⟩
  unfold VM.startGroupExitMembers
  rw [solo]
  exact ⟨files.tables framed.1 framed.2.1,framed.2.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
