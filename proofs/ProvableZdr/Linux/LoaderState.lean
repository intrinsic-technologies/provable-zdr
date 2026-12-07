import LinuxUserPrelude
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Memory
import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.LoadChunks
import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.WriteEvery
import ProvableZdr.Spec.Basic
import X86Proofs.Lift.Generated.Values
import X86Proofs.VM.Frame

/-!
# The loader's state: processes, signal actions, kept descriptors

- `build_processes`: the processes of the state `Loader.build` makes: one, the launched process as
  `execve` leaves it.
- `afterExec_handler`: after `execve` every signal's action is the default or ignored, so the process
  has no handler.
- `keptFile?_some`, `keptTty?_some`: what `keptFile?` and `keptTty?` read is in
  `Loader.closeOnExec launch.inherited`'s file table and open files, and a kept tty is one of the
  inherited ttys.
-/

namespace ProvableZdr.Linux

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (keptFile? keptTty? STDIN_FILENO STDOUT_FILENO)

/-! ## Fields of the loader's state -/

section Build
variable (program : Loader.Executable) (input : Loader.Input) (launch : Loader.Launch)
  (choice : Loader.Choice) (tid : Tid)

theorem build_processes :
    (Loader.build Machine.Profile.platform program input launch choice tid none).external.processes =
      (∅ : Std.TreeMap ProcessId Process compare).insert tid.toProcessId
        { Process.afterExec launch.keptLimits launch.inherited.ignoredSignals with
          externalParent := launch.inherited.parentTgid.map .pid, childSubreaper := launch.inherited.childSubreaper
          unkillableCleared := launch.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit } := rfl

end Build

/-! ## Signal actions and kept descriptors -/

/-- After `execve` every signal's action is the default or ignored: no handler. -/
theorem afterExec_handler (limits : ResourceLimits) (ignored : BitVec 64) (signal : Nat) :
    ((Process.afterExec limits ignored).action signal).handler = Signal.SIG_DFL ∨
      ((Process.afterExec limits ignored).action signal).handler = Signal.SIG_IGN := by
  unfold Process.action Process.afterExec
  generalize List.range' 1 Signal.NSIG = l
  suffices ∀ (m : Std.TreeMap Nat Signal.Action compare),
      (∀ s, (m.getD s {}).handler = Signal.SIG_DFL ∨ (m.getD s {}).handler = Signal.SIG_IGN) →
      ∀ s, ((l.foldl (fun actions signal =>
          if !Signal.unblockable signal && Signal.member ignored signal
          then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler =
            Signal.SIG_DFL ∨
        ((l.foldl (fun actions signal =>
          if !Signal.unblockable signal && Signal.member ignored signal
          then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler =
            Signal.SIG_IGN from
    this {} (fun s => by simp [Signal.SIG_DFL]) signal
  induction l with
  | nil => intro m hm; exact hm
  | cons x xs ih =>
    intro m hm
    simp only [List.foldl_cons]
    apply ih
    split
    · intro s
      rw [Std.TreeMap.getD_insert]
      split
      · exact Or.inr rfl
      · exact hm s
    · exact hm

theorem keptTty?_some {launch : Loader.Launch} {d : DescriptorNumber} {tty : TtyId}
    (h : keptTty? launch d = some tty) :
    ∃ file, keptFile? launch d = some file ∧ file.target = .tty tty ∧
      launch.inherited.ttys.contains tty = true := by
  unfold keptTty? at h
  cases hf : keptFile? launch d with
  | none => rw [hf] at h; cases h
  | some file =>
    rw [hf] at h
    refine ⟨file, rfl, ?_⟩
    change (match file.target with
      | OpenTarget.tty id => if launch.inherited.ttys.contains id = true then some id else none
      | _ => none) = some tty at h
    cases ht : file.target with
    | tty id =>
      rw [ht] at h
      simp only at h
      split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
    | _ => rw [ht] at h; cases h

theorem keptFile?_some {launch : Loader.Launch} {d : DescriptorNumber} {file : OpenFile}
    (h : keptFile? launch d = some file) :
    ∃ entry, (Loader.closeOnExec launch.inherited).1.descriptors.get? d = some entry ∧
      (Loader.closeOnExec launch.inherited).2.openFiles.get? entry.openFileId = some file := by
  unfold keptFile? at h
  generalize Loader.closeOnExec launch.inherited = p at h ⊢
  obtain ⟨a, b⟩ := p
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  exact h

end ProvableZdr.Linux
