import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.LinuxLemmas.ExecveValues

/-!
# Value-tracking walk of `execve`: shared pieces

The walks of `Execve.execute` in `Machine/ChildExecve.lean` forget the values the call reads.
The child's exec (image evidence, and the executable the exec installs) needs them: the path, the
file the lookup found, the launch record and the input. `execute_values` is that walk, up to the
call of `Execve.complete`: on lean-x86 it is `LinuxLemmas.Execve.Values.execute_values`, for any
program and ELF interpreter.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs

/-- The launch record `execve` builds from the caller (`Execve.launchFor`, private there). -/
def execLaunch (kernel : KernelData) (configuration : Loader.Configuration) (caller : Task)
    (process : Process) : Loader.Launch :=
  LinuxLemmas.Execve.launchFor kernel configuration caller process


/-- `Execve.openExecutable` (private there) for the executable: the lookup and the checks of the
file, with no interpreter open failure pending. -/
def execOpen (path : List UInt8) : ExceptT Loader.Failure SysM Files.StatResult.FoundFile :=
  LinuxLemmas.Execve.openExecutable path none

/-- `Execve.input` (private there): the argument and environment strings. -/
def execInput (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    ExceptT Errno SysM Loader.Input :=
  LinuxLemmas.Execve.input path argv envp stackLimit mayFail

theorem run_getAddressSpace {ctx last : Context} {space : AddressSpace}
    (ran : getAddressSpace.run ctx = .ok (space, last)) :
    last = ctx ∧ ctx.kernel.currentSpace? = some space := by
  unfold getAddressSpace at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

theorem run_getProcess {ctx last : Context} {p : Process} (ran : getProcess.run ctx = .ok (p, last)) :
    last = ctx ∧ ctx.kernel.currentProcess? = some p := by
  unfold getProcess at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

/-- The values a run of `execve` reads on its way to a new program, for a caller that is the only
thread of its group: the path it copied, the file its lookup found, the launch record, the
strings, the decoded file, its ELF interpreter and the loader's choices. The run ends in
`Execve.complete` on the caller's kernel with the RLIMIT_NPROC flag cleared and the rseq refresh
requested (`LinuxLemmas.Execve.Values.Values`). -/
theorem execute_values {raw : RawArguments} {ctx last : Context} {ip sp : Nat} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (alone : ((ctx.kernel.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    (ran : (Execve.execute raw).run ctx = .ok (.executes ip sp, last)) :
    LinuxLemmas.Execve.Values.Values raw ctx tid task (.executes ip sp) last :=
  LinuxLemmas.Execve.Values.execute_values current found alone (fun _ h => nomatch h) ran

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
