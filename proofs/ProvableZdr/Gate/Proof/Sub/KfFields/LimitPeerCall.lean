import ProvableZdr.Gate.Proof.Sub.KfFields.LimitRows
import ProvableZdr.Gate.Proof.Sub.KfFields.PrlimitSet

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk Procs
open Files.WriteActions (KernelKeeps)
open Files.WriteActions.KernelKeeps

private theorem other_group {pid other : ProcessId} {k : KernelData} (diff : pid ≠ other) (f : Process → Process) :
    Back pid k (k.modifyProcess other f) := by
  intro lim found
  rw [Procs.process?_modifyProcess] at found
  simpa [diff,Ne.symm diff] using found

private theorem copy {pid k a b addr bytes} (copied : KernelData.copyToUser a addr bytes = some b)
    (old : Back pid k a) : Back pid k b := by
  cases MemoryFrame.copy copied
  exact old

set_option maxHeartbeats 1200000 in
private theorem body {pid : ProcessId} {ctx last : Context} {v t} (args : Prlimit64.Arguments)
    (selected : ctx.kernel.currentTask? = some t) (diff : pid ≠ t.process)
    (ran : (Prlimit64.execute args).run ctx = .ok (v,last)) : Back pid ctx.kernel last.kernel := by
  unfold Prlimit64.execute at ran
  let prior := ctx
  change Back pid prior.kernel last.kernel
  cases active : (args.newLimit != 0) <;> simp only [active, Bool.false_eq_true, ↓reduceIte] at ran
  all_goals first
    | (obtain ⟨_,c,access,tail⟩ := run_bind_ok ran
       have same : c.kernel = prior.kernel := Reads.access _ _ _ access
       clear ran
       have ran := tail)
    | (let c := ctx
       have same : c.kernel = prior.kernel := rfl)
  all_goals
    have rest := Transfers.run_get_bind ran
    obtain ⟨caller,c1,got,rest⟩ := run_bind_ok rest
    obtain ⟨rfl,hit⟩ := run_getCurrentTask got
    cases Option.some.inj (hit.symm.trans (same ▸ selected))
    let F := Back pid prior.kernel
    have old := Back.tables (pid := pid) (congrArg KernelData.processes same)
    have updated (n : ResourceLimit) (res : Nat) := old.trans (other_group diff
      (fun p => {p with limits := p.limits.insert res n}))
    apply (show KernelKeeps F _ from ?_) old rest
    clear ran rest
    repeat' first
      | (apply (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange ProvableZdr.Gate.Proof.KernelFrame.return_effect)
          <;> first | exact old | exact updated _ _)
      | (apply (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange ProvableZdr.Gate.Proof.KernelFrame.store_pair)
          <;> first | exact old | exact updated _ _ | exact copy)
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
          ProvableZdr.Gate.Proof.KernelFrame.reads) (prlimit_choice_reads ..)
      | (try dsimp only) <;> first
        | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
            ProvableZdr.Gate.Proof.KernelFrame.reads) Reads.space
        | with_reducible exact process
        | with_reducible exact current
        | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
            ProvableZdr.Gate.Proof.KernelFrame.reads) (Reads.require ..)
        | with_reducible exact KernelKeeps.ret (base := F) _
        | with_reducible exact KernelKeeps.stop (base := F) _
        | with_reducible apply KernelKeeps.branch
        | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
        | split

theorem peer_prlimit {s : KernelState} {tid answers r} (pid : ProcessId) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (other : pid ≠ tid.toProcessId)
    (nr : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Back pid s.external r.kernel := by
  rw [nr] at ran
  obtain ⟨_,_,_,_,inner,_,sweep,eq⟩ := Files.dispatch_return
    (show catalog.lookup 302 = some (Handler.returning fun raw => growingStacks (Prlimit64.execute (.decode raw))) from rfl) ran
  rw [eq]
  apply Back.trans _ (.tables (Files.driver_processes sweep))
  apply stack_retries (Q := fun _ k => Back pid s.external k) _ inner
  intro ctx next v growth raw
  obtain ⟨selected,row,_⟩ := pendingSyscall_lookup call
  have present : ctx.kernel.currentTask? = some call.task := by
    simp [KernelData.currentTask?,growth.quiet.current,selected,KernelData.task?,growth.quiet.tasks]
    exact row
  have diff := mi.procs.choose_spec.leaders tid call.task row
  exact (Back.tables growth.quiet.processes).trans (body _ present (diff ▸ other) raw)

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
