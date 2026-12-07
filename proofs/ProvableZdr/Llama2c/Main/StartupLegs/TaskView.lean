import ProvableZdr.Llama2c.Main.StartupLegs.Physical

namespace ProvableZdr.Llama2c.Composition.Startup

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Llama2c Spec Concrete
open Spec.Llama2c

/-- Entering and settling the two TLS syscalls can change the selected task's
    phase and clear-child-TID pointer. Its file table and space stay selected. -/
theorem Physical.taskView {l : Launch} {s z : KernelState} {task phase ptr}
    (h : Physical l s) (cur : s.external.current = some l.tid)
    (found : s.external.task? l.tid = some task)
    (same : z.external = s.external.setTask l.tid {task with phase, clearChildTid := ptr})
    (active : phase = .user ∨ ∃ e, phase = .syscall e)
    (kernel : KernelFacts l z) : Physical l z := by
  let u := {task with phase, clearChildTid := ptr}
  have select : z.external.task? l.tid = some u := by simp [same, task?_setTask, u]
  have file (fd : DescriptorNumber) : descriptorFile? z l.tid fd = descriptorFile? s l.tid fd := by
    simp only [descriptorFile?, select, found, Option.bind_some]
    rw [same]
    rfl
  have ident (fd : DescriptorNumber) : descriptionId? z l.tid fd = descriptionId? s l.tid fd := by
    simp only [descriptionId?, select, found, Option.bind_some]
    rw [same]
    rfl
  have view : Memory.space z.external = Memory.space s.external := by
    unfold Memory.space
    rw [same, currentSpace_setTask _ _ task u cur found rfl]
  refine ⟨?_, ?_, kernel, h.inode.of_view view (by rw [same]; rfl), view.trans h.space, ?_⟩
  · refine ⟨?_, ?_, fun fd f seen => h.safe.opened fd f ((file fd) ▸ seen), ?_, ?_, ?_⟩
    · intro id other lookup
      rw [same, task?_setTask] at lookup
      by_cases eq : l.tid = id
      · subst id
        rw [ite_eq_left rfl] at lookup
        cases lookup
        refine ⟨(h.safe.completions _ _ found).1, ?_, ?_⟩
        · rintro e w block
          rcases active with rfl | ⟨sys, rfl⟩ <;> cases block
        · rintro e w interrupted
          rcases active with rfl | ⟨sys, rfl⟩ <;> cases interrupted
      · rw [ite_eq_right eq] at lookup
        exact h.safe.completions _ _ lookup
    · unfold FileSystemUnchanged at *
      rw [same]
      exact h.safe.files
    · intro t sp ht hs
      rw [select] at ht
      cases ht
      rw [same] at hs
      exact h.safe.mapped task sp found hs
    · intro tty
      unfold ttyWritten
      rw [same]
      exact h.safe.ttys tty
    · unfold pipeBytes
      rw [same]
      exact h.safe.bounded
  · refine ⟨(file 0).trans h.pipes.stdin, (file 1).trans h.pipes.stdout, (file 2).trans h.pipes.stderr,
      fun fd member => (ident fd).trans (h.pipes.identities fd member), ?_, ?_, ?_, ?_⟩
    all_goals rw [same]
    · exact h.pipes.source
    · exact h.pipes.closed
    · exact h.pipes.sink
    · exact h.pipes.reader
  · rw [same]
    exact singleSpace_setTask h.single cur found rfl

end ProvableZdr.Llama2c.Composition.Startup
