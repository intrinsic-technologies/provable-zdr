import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferFrame
import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.IoRetry Sub.IoRetry.GrewWalk

/-- During repeated stack growth the descriptor condition is stable and only the
caller's space grows. The completed body supplies its transfer frame. -/
theorem reply_retries {s : KernelState} {tid answers cpu last out raw} {body : SysM Outcome}
    (call : KernelData.PendingSyscall s.external tid) (mi : MachineInv s) {targets : KernelData → Prop}
    (initial : targets s.external)
    (targetGrow : ∀ {k}, targets k → ∀ id start count perms kind, targets (StackGrowth.grow k id start count perms kind))
    (owns : ∀ {c : Context} {id start count rem}, OwnState call.task.space c.kernel → targets c.kernel →
      body.run c = .error (.input (.grewStack id start count rem)) → id = call.task.space.val)
    (keeps : ∀ {c last : Context} {out}, Grown call.task.space s.external c.kernel → c.kernel.hostFacts = s.external.hostFacts →
      OwnState call.task.space c.kernel → targets c.kernel → body.run c = .ok (out,last) → out ≠ .exits →
      IoRows s.external last.kernel ∧ IoSockets raw s.external last.kernel ∧ IoDescriptions s.external last.kernel)
    (completed : (growingStacks body).run {kernel := s.external, answers := answers, cpu := cpu} = .ok (out,last))
    (alive : out ≠ .exits) :
    IoRows s.external last.kernel ∧ IoSockets raw s.external last.kernel ∧ IoDescriptions s.external last.kernel := by
  have source : OwnState call.task.space s.external := by
    refine ⟨?_,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.sockets⟩
    intro t found
    have row : s.external.currentTask? = some call.task := by
      simp only [KernelData.currentTask?,call.selected,Option.bind_some]
      exact Option.get_mem call.present
    exact congrArg Task.space (Option.some.inj (found.symm.trans row))
  apply KernelFrame.stack_retries_with (S := fun k => Grown call.task.space s.external k ∧
    k.hostFacts = s.external.hostFacts ∧ OwnState call.task.space k ∧ targets k)
    (Q := fun out k => out ≠ .exits → IoRows s.external k ∧ IoSockets raw s.external k ∧ IoDescriptions s.external k)
    ⟨Grown.refl _ _,rfl,source,initial⟩ _ _ completed alive
  · rintro c id start count rem stack ⟨grew,host,own,target⟩ failed _
    obtain rfl := owns own target failed
    change _ ∧ _ ∧ _ ∧ targets (StackGrowth.grow c.kernel call.task.space _ _ _ _)
    refine ⟨grew.trans (Grown.grow _ _ _ _ _ _),?_,?_,targetGrow target _ _ _ _ _⟩
    · unfold StackGrowth.grow
      split <;> exact host
    · unfold StackGrowth.grow
      split <;> exact own.tables rfl rfl ⟨own.ready.root,own.ready.init,own.ready.actions⟩ own.sockets
  · rintro c last out ⟨grew,host,own,target⟩ ran ne
    exact keeps grew host own target ran ne

theorem transfer_retries {s : KernelState} {tid answers cpu last out raw} {body : SysM Outcome}
    (call : KernelData.PendingSyscall s.external tid) (mi : MachineInv s) {targets : KernelData → Prop}
    (initial : targets s.external)
    (targetGrow : ∀ {k}, targets k → ∀ id start count perms kind, targets (StackGrowth.grow k id start count perms kind))
    (owns : ∀ {c : Context} {id start count rem}, OwnState call.task.space c.kernel → targets c.kernel →
      body.run c = .error (.input (.grewStack id start count rem)) → id = call.task.space.val)
    (keeps : ∀ {c last : Context} {out}, targets c.kernel → body.run c = .ok (out,last) →
      out ≠ .exits → TransferFrame c.kernel last.kernel)
    (completed : (growingStacks body).run {kernel := s.external, answers := answers, cpu := cpu} = .ok (out,last))
    (alive : out ≠ .exits) :
    IoRows s.external last.kernel ∧ IoSockets raw s.external last.kernel ∧ IoDescriptions s.external last.kernel :=
  reply_retries call mi initial targetGrow owns (fun grew host _ target ran ne =>
    TransferFrame.afterGrowth call grew host (keeps target ran ne) raw mi.sockets) completed alive

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
