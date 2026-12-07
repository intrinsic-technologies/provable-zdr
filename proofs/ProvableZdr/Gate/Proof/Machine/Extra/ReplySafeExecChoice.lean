import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecSettings

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open Walk Execs Sub.ExecIsolation

theorem skipOk {α β} {op : SysM α} {next : α → SysM β} {c u v why}
    (ran : op.run c = .ok (v,u)) (bad : (op >>= next).run c = .error why) :
    (next v).run u = .error why := by
  rw [StateT.run_bind,ran] at bad
  exact bad

private theorem answer {α : Type} {c : Context} {f : Answer → SysM α} {why}
    (continuation : ∀ ans last, (f ans).run last = .error why → Boot.QuietStop why)
    (failed : (readAnswer >>= f).run c = .error why) : Boot.QuietStop why := by
  cases packet : c.answers with
  | nil =>
    have ran : readAnswer.run c = .error (.input .missing) := by
      simp [readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
    rw [StateT.run_bind,ran] at failed
    cases failed
    exact .input _
  | cons hd tl =>
    have ran : readAnswer.run c = .ok (hd,{c with answers := tl}) := by
      simp [readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
    exact continuation hd _ (skipOk ran failed)

/-- Every malformed, truncated or impossible ASLR packet (`Execve.Choice.read`) is a quiet input
refusal. -/
theorem choiceQuiet {exe c why} (bad : (LinuxUser.Syscalls.Execve.Choice.read exe).run c = .error why) :
    Boot.QuietStop why := by
  revert bad
  unfold LinuxUser.Syscalls.Execve.Choice.read
  repeat' first
    | (with_reducible apply answer; intro item next; split)
    | (simp only [bind_assoc, pure_bind])
    | (split)
    | (intro bad; cases bad; exact .input _)
    | (intro bad; cases bad)
  all_goals (intro bad; dsimp only at bad; split at bad <;> cases bad <;> exact .input _)

/-- `peekError?` leaves the context unchanged and gives the error of the first answer. -/
private theorem peekError_run (ctx : Context) :
    (peekError? : SysM (Option Errno)).run ctx =
      pure ((match ctx.answers with | .error e :: _ => some e | _ => none), ctx) := by
  rcases ctx with ⟨k, answers, evs, fg, cpu⟩
  cases answers with
  | nil => rfl
  | cons a rest => cases a <;> rfl

theorem pathAllocation (c : Context) : ∃ allocation last, CopyPathAllocation.read.run c = .ok (allocation,last) ∧
    last.kernel = c.kernel := by
  obtain ⟨k, answers, evs, fg, cpu⟩ := c
  cases answers with
  | nil => exact ⟨.available, _, rfl, rfl⟩
  | cons a rest =>
    cases a with
    | error e =>
      by_cases mem : e = Errno.ENOMEM
      · subst mem
        exact ⟨.outOfMemory, _, rfl, rfl⟩
      · refine ⟨.available, ⟨k, .error e :: rest, evs, fg, cpu⟩, ?_, rfl⟩
        unfold CopyPathAllocation.read
        simp only [StateT.run_bind, peekError_run, pure_bind, mem, ↓reduceIte] <;> rfl
    | _ => exact ⟨.available, _, rfl, rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
