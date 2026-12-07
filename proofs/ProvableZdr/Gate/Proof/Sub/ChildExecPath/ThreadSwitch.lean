import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadRestart
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadDelivery
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame

theorem PathState.absent {s tid} (missing : s.external.task? tid = none) : PathState s tid := by
  have off : taskResume? s tid = none := by simp [taskResume?,missing]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  all_goals intro _ hit; first | rw [missing] at hit; contradiction | rw [off] at hit; contradiction

theorem KernelPath.absent {s u tid} (missing : u.external.task? tid = none) : KernelPath s u tid := by
  have off : taskResume? u tid = none := by simp [taskResume?, missing]
  refine ⟨.absent missing, ?_, ?_, ?_⟩
  · intro r shown; rw [off] at shown; contradiction
  · intro r shown; rw [off] at shown; contradiction
  · intro t _ _ found; rw [missing] at found; contradiction

theorem StoredRows.set {base tid k} (old : StoredRows base tid k) {id} (t : Task)
    (row : id = tid → StoredPhase base tid t.phase) : StoredRows base tid (k.setTask id t) := by
  intro v hit
  rw [task?_setTask] at hit
  split at hit
  · rename_i eq; cases hit; exact row eq
  · exact old _ hit

theorem ThreadRows.inactive {base tid} {s : KernelState} {k : KernelData} (cpu : VM.ProcessorReady s) (setup : VM.SyscallSetup s)
    (saved : StoredRows base tid k) (off : ∀ t, k.task? tid = some t → k.current = some tid → t.phase ≠ .user) :
    ThreadRows base {s with external := k} tid :=
  ⟨cpu.external _,setup.external _,saved,fun t row ph cur => (off t row cur ph).elim⟩

/-- Install a context for the selected task and keep each other task's stored entry. -/
theorem ThreadRows.install {base s tid id k} (old : ThreadRows base s tid) (rows : StoredRows base tid k)
    (t : Task) (ctx : Machine.ThreadContext) (selected : k.current = some id)
    (saved : id = tid → StoredContext base tid ctx) :
    ThreadRows base {ctx.installUser s with external := k.setTask id {t with phase := .user}} tid := by
  refine ⟨old.cpu.install ctx 3 ctx.RIP _,old.setup.install ctx 3 ctx.RIP _,rows.set _ (fun _ => trivial),?_⟩
  intro task row ph cur
  have eq : id = tid := Option.some.inj (selected.symm.trans cur)
  exact ⟨(saved eq).1 s _ old.cpu,(saved eq).2⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
