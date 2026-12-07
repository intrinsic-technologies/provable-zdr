import ProvableZdr.Gate.Proof.Sub.KfProvenance.EdgeRead
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ResumeBody
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeGrown
import ProvableZdr.Gate.Contracts.Reply.ParentDispatch

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A resumed scalar pipe read copies from the retained pipe into the saved
buffer. Recording the return, restoring selection, and releasing the wait
preserve the memory in which the trace observes that byte. -/
theorem edgeCopy_resumed {h s w u answers es c file id fd len task entry q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (one : c.result = some 1)
    (source : s.external.task? pid1 = some task) (wait : task.phase = .blocked entry (.pipeRead fd c.args.arg2 len))
    (opened : (Edge.mk s (.resume pid1 answers) u es).callFile c = some file) (target : file.target = .pipe id)
    (pipe : s.external.pipe? id = some q) (nonempty : q.isEmpty = false) :
    EdgeCopy ⟨s,.resume pid1 answers,u,es⟩ id c.args.arg2 := by
  obtain ⟨r, run, _⟩ := Contracts.Attempt.resume_step_run step
  obtain ⟨kernel, _⟩ := Contracts.Reply.accepted_resume run step
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨g, m, t, en, reason, grown, _, found, blocked, trace, _, sweep⟩ :=
    Resume.resume_trace_grown (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (facts.waits pid1) run
  cases Option.some.inj (source.symm.trans found)
  cases blocked.symm.trans wait
  obtain @⟨body, ctx, mid, out, committed, notes, choice, start, ran, recorded, release⟩ := trace
  have held : s.external.openFiles.openFiles.get? fd = some file := by
    simpa [Edge.callFile, source, Task.heldWait, blocked, Wait.references] using opened
  have atFile : ctx.kernel.openFiles.openFiles.get? fd = some file := by rw [start, grown]; exact held
  have atPipe : ctx.kernel.pipe? id = some q := by rw [start, grown]; exact pipe
  have selected : ctx.kernel.current = some pid1 := by rw [start]; rfl
  have atTask : ctx.kernel.currentTask? = some {task with phase := .syscall entry} := by
    rw [start]
    change (({g with current := some pid1} : KernelData).setTask pid1 {task with phase := .syscall entry}).task? pid1 = _
    simp [task?_setTask]
  have safe : VM.NoKvm ctx.kernel := by rw [start, grown]; exact ⟨inv.endpoint.noKvm.files, inv.endpoint.noKvm.vms⟩
  have raw : (Syscalls.Pipe.resumeRead fd [⟨c.args.arg2.toNat,len⟩] len).run ctx = .ok (out,mid) := by
    cases choice with
    | retry eq => cases eq; exact ran
    | signal eq => cases eq
    | interrupt eq => cases eq; exact (nonempty_interrupt atFile target atPipe nonempty ran).elim
  obtain ⟨⟨v, rfl⟩, curMid, heldMid, safeMid⟩ := nonempty_retry atFile target atPipe nonempty safe raw
  cases recorded with
  | returns tid t v sel _ =>
    cases Option.some.inj ((curMid.trans selected).symm.trans sel)
    let final := {(mid.kernel.setTask pid1 (Resume.returnedTask t entry (.pipeRead fd c.args.arg2 len) v))
      with current := g.current}
    have released : VM.ReleaseKept final m :=
      release_pipe_wait (k := final) heldMid target ⟨safeMid.files,safeMid.vms⟩ release
    have endKernel := kernel.trans (sweep released.noKvm)
    have atU : u.external.task? pid1 = some (Resume.returnedTask t entry (.pipeRead fd c.args.arg2 len) v) := by
      rw [endKernel]
      change m.tasks.get? pid1 = _
      rw [released.tasks]
      change ((mid.kernel.setTask pid1 _).task? pid1) = _
      simp [task?_setTask]
    obtain ⟨who, _, _, _, _, _, _, _, value⟩ := Contracts.Attempt.call_resume rfl seen
    have observed : (Contracts.Attempt.callValue u pid1).map BitVec.toInt = some 1 := by
      simpa only [who] using value.symm.trans one
    have vOne : v = 1 := by
      cases code : Errno.restartCode? v with
      | some code => simp [Contracts.Attempt.callValue,atU,Resume.returnedTask,code] at observed
      | none =>
        apply BitVec.toInt_inj.mp
        simpa [Contracts.Attempt.callValue,atU,Resume.returnedTask,code,Contracts.Attempt.complete_rax] using observed
    rw [vOne] at raw
    obtain ⟨p, n, sc, hit, positive, scatter, spaces, backing⟩ := statusCopy_resumed atFile target raw
    refine ⟨ctx, _, len, ⟨p, n, sc, hit, positive, scatter, ?_, ?_⟩, ?_, atTask,
      inv.endpoint.refined.machine.images.taskSpace task source⟩
    · rw [endKernel]; exact released.spaces.trans spaces
    · rw [endKernel]; exact released.backing.trans backing
    · rw [start, grown]; rfl

end ProvableZdr.Gate.Proof.Sub.KfProvenance
