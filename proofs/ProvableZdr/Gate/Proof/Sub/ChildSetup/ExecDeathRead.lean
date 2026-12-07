import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs ExecIsolation

/-- The exiting handler reached completion with the inode returned by its own
path lookup: `LinuxLemmas.Execve.Values.execute_values` for an exiting run, which keeps the path it
copied, the file its lookup found, and the pending work (for that file) `Execve.complete` runs from
the caller's row with the RLIMIT_NPROC flag cleared and the rseq refresh requested. -/
theorem read {raw : RawArguments} {ctx last : Context} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (alone : ((ctx.kernel.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (ran : (Execve.execute raw).run ctx = .ok (.exits, last)) :
    LinuxLemmas.Execve.Values.Values raw ctx tid task .exits last :=
  LinuxLemmas.Execve.Values.execute_values current found alone (fun _ bad => nomatch bad) ran

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
