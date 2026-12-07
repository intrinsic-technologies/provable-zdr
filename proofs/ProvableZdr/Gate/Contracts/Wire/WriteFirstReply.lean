import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

/-- A selected task waiting for its first reply to this exact syscall entry. -/
def SelectedPending (k : KernelData) (tid : Tid) (entry : SyscallEntry) : Prop :=
  k.current = some tid ∧ ∃ t, k.task? tid = some t ∧ t.phase = .syscall entry

theorem pending_before_frame {k u tid entry} (keep : ChildKept k u)
    (pending : SelectedPending u tid entry) : SelectedPending k tid entry := by
  obtain ⟨cpu,t,found,ph⟩ := pending
  obtain ⟨old,lookup,kept⟩ := keep.tasks tid t found
  exact ⟨keep.called tid t entry found ph cpu,old,lookup,kept.2.2.1 entry ph⟩

/-- Completing any gate syscall cannot leave a selected pending caller.
A return restores user mode, while blocking and exit deselect the CPU. -/
theorem complete_clears_selected_pending {s u : KernelState} {r : Syscalls.Result} {t es}
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ c fp, r.outcome ≠ .restores c fp)
    (ran : Engine.completeSyscall P s t r = .next u es) {tid entry} :
    ¬ SelectedPending u.external tid entry := by
  intro pending
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
      have live : Files.DeliveryReady resumed.external := by
        refine ⟨ready.root,?_,ready.actions⟩
        change ((r.kernel.setTask t {c.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst t
          have old := ready.init
          rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
          exact old
        · exact ready.init
      obtain ⟨cpu,task,found,ph⟩ := pending_before_frame (ChildKept.default_delivery live ran) pending
      have same : tid = t := Option.some.inj (cpu.symm.trans c.selected)
      subst tid
      change (r.kernel.setTask t {c.task with phase := .user}).task? t = some task at found
      rw [task?_setTask] at found
      simp only [ite_true,Option.some.injEq] at found
      subst task
      cases ph
  | blocked =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran; cases pending.1
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      cases pending.1
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i off
    cases ran
    have cur : r.kernel.current = some tid := pending.1
    simp [cur] at off
  | executes pc sp =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i selected new old current active prior
    split at ran <;> try contradiction
    rename_i ok
    obtain ⟨cpu,task,found,ph⟩ := pending_before_frame (ChildKept.default_delivery ready ran) pending
    have same : tid = selected := Option.some.inj (cpu.symm.trans current)
    subst tid
    have lookup : r.kernel.task? selected = some new := by simpa [KernelData.currentTask?,current] using active
    cases Option.some.inj (lookup.symm.trans found)
    simp [ph,Task.Phase.isUser] at ok
  | restores c fp => exact noRestore c fp out

end ProvableZdr.Gate.Contracts.Wire
