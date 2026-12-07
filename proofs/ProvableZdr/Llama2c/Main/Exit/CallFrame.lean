import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Main.Exit.Ready

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- The release observations at an exit instruction depend on its external kernel. -/
theorem safeAtKernel {l : Launch} {s t : KernelState} (kernel : t.external = s.external)
    (old : Safe l.initial s l.tid l.ports) : Safe l.initial t l.tid l.ports := by
  cases s
  cases t
  cases kernel
  exact ⟨old.completions, old.files, old.opened, old.mapped, old.ttys, old.bounded⟩

/-- Kernel timers may expire before exit_group enters the kernel. Each step
preserves the file and pipe observations of the original release launch. -/
theorem expiriesSafe {l : Launch} (s : KernelState) {k u : KernelData}
    (timers : TimersExpired k u) (old : Safe l.initial {s with external := k} l.tid l.ports) :
    Safe l.initial {s with external := u} l.tid l.ports := by
  induction timers with
  | refl => exact old
  | @expire _ _ _ _ _ deadline time found target _ _ ih =>
    exact ih (BuildTokenizerSampler.safeAfterExpiry deadline time old found target)

/-- Changing the sole issuing task to the real pending syscall leaves every
descriptor lookup and every file mapping in that task unchanged. -/
theorem pendingSafe {l : Launch} {s : KernelState} {k : KernelData}
    (change : PhaseChanged s.external k l.tid) (old : Safe l.initial s l.tid l.ports)
    {now : Task} {entry : SyscallEntry} (selected : k.task? l.tid = some now)
    (syscall : now.phase = .syscall entry) : Safe l.initial {s with external := k} l.tid l.ports := by
  obtain ⟨task, phase, found, _, _, rfl⟩ := change
  have current : (s.external.setTask l.tid {task with phase}).task? l.tid = some {task with phase} := by
    simp [task?_setTask]
  obtain rfl := Option.some.inj (selected.symm.trans current)
  refine ⟨?_, old.files, ?_, ?_, old.ttys, old.bounded⟩
  · intro id t present
    change (s.external.setTask l.tid {task with phase}).task? id = some t at present
    by_cases same : id = l.tid
    · subst id
      obtain rfl := Option.some.inj (present.symm.trans current)
      refine ⟨(old.completions _ _ found).1, ?_, ?_⟩
      all_goals intro e w eq; rw [syscall] at eq; contradiction
    · apply old.completions id t
      simpa only [task?_setTask, Ne.symm same, ↓reduceIte] using present
  · intro fd f lookup
    apply old.opened fd f
    have desc : descriptorFile? {s with external := s.external.setTask l.tid {task with phase}}
        l.tid fd = descriptorFile? s l.tid fd := by
      unfold descriptorFile?
      change ((s.external.setTask l.tid {task with phase}).task? l.tid).bind _ = (s.external.task? l.tid).bind _
      rw [current, found]
      rfl
    exact desc ▸ lookup
  · intro t sp present space
    obtain rfl := Option.some.inj (present.symm.trans current)
    exact old.mapped task sp found space

end ProvableZdr.Llama2c.Main.Exit
