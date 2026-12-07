import ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimitWalk
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitObserved
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitReturn
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInput

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

private theorem installed_effect {k m u : KernelData} {pid key lim}
    (raw : m.processes = (k.modifyProcess pid fun p => {p with limits := p.limits.insert key lim}).processes)
    (completed : Stored m u) : Effect pid (some (key,lim)) k u := by
  intro p found
  have after_ : (m.process? pid).map Process.limits = some p.limits :=
    (completed.limits pid).symm.trans (by simp only [found,Option.map_some])
  let update (p : Process) := {p with limits := p.limits.insert key lim}
  have observed : ((k.modifyProcess pid update).process? pid).map Process.limits = some p.limits := by
    simpa only [KernelData.process?,raw,update] using after_
  rw [Procs.process?_modifyProcess,ite_eq_left rfl] at observed
  obtain ⟨next,source,limits⟩ := Option.map_eq_some_iff.mp observed
  obtain ⟨prev,row,rfl⟩ := Option.map_eq_some_iff.mp source
  exact ⟨prev,row,limits.symm⟩

set_option maxHeartbeats 1000000 in
/-- On a returning setter edge the recorded pair determines the exact process limit update,
including the effects of signal delivery after the handler. -/
theorem setter_effect {s u : KernelState} {tid answers es c} {observed : ByteArray}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (number : Engine.syscallNumber call.entry.context = 302)
    (called : (Edge.mk s (.reply answers) u es).call = some c) (zero : c.result = some 0)
    (self : c.args.arg1 = 0) (input : c.args.arg3 ≠ 0) (output : c.args.arg4 = 0)
    (bytes : memory s tid c.args.arg3.toNat Prlimit64.pairSize = some observed)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Effect tid.toProcessId (setting tid ⟨s,.reply answers,u,es⟩) s.external u.external := by
  let raw := Engine.syscallArguments call.entry.context
  have args : c.args = raw := by
    simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] at called
    cases called
    rfl
  have tidAt : c.tid = tid := by
    simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] at called
    cases called
    rfl
  have nrAt : c.nr = 302 := by
    simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] at called
    cases called
    rw [number]
    rfl
  have selfPID : (Prlimit64.Arguments.decode raw).pid = 0 := by
    change raw.arg1.setWidth 32 = 0
    rw [← args,self]
    rfl
  have seen := called
  have key : setting tid ⟨s,.reply answers,u,es⟩ =
      some ((Prlimit64.Arguments.decode raw).resource.toNat,Prlimit64.decode observed.data.toList) := by
    have nz : c.args.arg3 ≠ 0#64 := input
    simp [setting,isSetter,called,zero,tidAt,nrAt,Prlimit64.Arguments.decode,self,
      nz,output,bytes,guard,args.symm]
  rw [key]
  have access := access_of_memory call.selected (pendingSyscall_lookup call).2.1
    (show 0 < Prlimit64.pairSize by decide) bytes
  rw [args] at access input output bytes
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) raw answers (Engine.cpuInfo P) with
  | error reason => rw [run] at step; cases reason <;> contradiction
  | ok r =>
    rw [run] at step
    have native : Syscalls.execute s.external 302 raw answers (Engine.cpuInfo P) = .ok r := number ▸ run
    obtain ⟨v,out,frame,ready,leaders⟩ := Extra.ChildTrack.limit_dispatch (raw := raw) mi output (fun _ => access) native
    have ret := observed_return mi call pending frame ready leaders out step seen zero
    subst v
    have row := (pendingSyscall_lookup call).2.1
    have table := dispatch_observed (raw := raw) call.selected row selfPID input output access bytes native out
    have leader := mi.procs.choose_spec.leaders tid call.task row
    rw [leader] at table
    exact installed_effect table (completion_storage ready (handler_unregistered mi call run)
      (fun ctx fp bad => by rw [out] at bad; cases bad) step)

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
