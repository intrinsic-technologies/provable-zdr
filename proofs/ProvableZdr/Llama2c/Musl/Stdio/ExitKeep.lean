import ProvableZdr.Llama2c.Musl.Stdio.WriterCase
import ProvableZdr.Llama2c.Musl.Stdio.StdoutPrefix

/-!
# Exit readiness across the stdout writers

`exit_group` asks the kernel for `LinuxUserProofs.VM.ExitReady` (current task quiet, the only task,
its process ready to exit). A pending stdout flush at shutdown runs the installed writer, whose
history changes the task phase, the tty and the backing store. None of these touches the task or
process tables beyond the phase, so readiness survives every writer return.
-/

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Every task ready to exit in `k` is ready to exit in `k'`. -/
def ExitKeep (k k' : KernelData) : Prop :=
  ∀ tid, LinuxUserProofs.VM.ExitReady k tid → LinuxUserProofs.VM.ExitReady k' tid

theorem ExitKeep.refl (k : KernelData) : ExitKeep k k := fun _ h => h

theorem ExitKeep.trans {a b c : KernelData} (h : ExitKeep a b) (g : ExitKeep b c) : ExitKeep a c :=
  fun t r => g t (h t r)

theorem ExitKeep.backing (k : KernelData) (b : BackingStore) : ExitKeep k {k with backing := b} := by
  intro tid h
  obtain ⟨quiet,pos,t,p,ready,fresh⟩ := h
  exact ⟨quiet,pos,t,p,⟨ready.found,ready.group,ready.alone,ready.robust,ready.namespaceReady,ready.children,
    ready.modeled,ready.notifying,ready.zombies.of_processes rfl⟩,fresh⟩

theorem ExitKeep.of_kept {k k' : KernelData} {W} (fr : KeptBytes k k' W) : ExitKeep k k' := by
  obtain ⟨b,rfl⟩ := fr.eq; exact ExitKeep.backing k b

theorem ExitKeep.of_eq {k k' : KernelData} (h : k'=k) : ExitKeep k k' := h ▸ ExitKeep.refl k

/-- A phase change of any task keeps readiness: a ready task is the only one. -/
theorem ExitKeep.phase {k k' : KernelData} {t : Tid} (hp : PhaseChanged k k' t) : ExitKeep k k' := by
  intro tid h
  obtain ⟨_,_,ready,_⟩ := h.alone
  obtain ⟨task,_,found,_⟩ := id hp
  obtain rfl := eq_of_task?_alone ready.alone found
  exact h.phaseChanged hp

theorem ExitKeep.tty (k : KernelData) (id : TtyId) (f : Tty → Tty) : ExitKeep k (k.modifyTty id f) := by
  intro tid h
  obtain ⟨quiet,pos,t,p,ready,fresh⟩ := h
  exact ⟨quiet,pos,t,p,⟨ready.found,ready.group,ready.alone,ready.robust,ready.namespaceReady,ready.children,
    ready.modeled,ready.notifying,ready.zombies.of_processes rfl⟩,fresh⟩

theorem WriteRequest.Effect.exitKeep {k id bs raw out} (e : WriteRequest.Effect k id bs raw out) : ExitKeep k out := by
  cases e
  case output => exact ExitKeep.tty _ _ _
  all_goals exact ExitKeep.refl _

theorem Winsize.Effect.exitKeep {k sp p raw out} (e : Winsize.Effect k sp p raw out) : ExitKeep k out := by
  cases e
  case hungUp => exact ExitKeep.refl _
  case reported => exact ExitKeep.backing _ _

theorem WriteRequest.Post.exitKeep {a o rs} (post : WriteRequest.Post a o rs) : ExitKeep a.caller.mem o.store := by
  obtain ⟨_,_,_,_,_,_,_,_,_,phase,_,effect,restore,_,_,done_⟩ := post
  exact (ExitKeep.of_kept (WriteRequest.frame _)).trans ((ExitKeep.phase phase).trans
    (effect.exitKeep.trans ((ExitKeep.phase restore).trans (ExitKeep.of_kept done_.frame))))

theorem StdoutWrite.Post.exitKeep {a o rs} (post : StdoutWrite.Post a o rs) : ExitKeep a.caller.mem o.store := by
  obtain ⟨_,_,_,_,_,_,_,inner,mid,_,_,_,io,child,body,_,store⟩ := post
  have toInner : ExitKeep _ inner.mem := child.memory ▸ ExitKeep.of_kept (StdoutWrite.childFrame _ _ _)
  rw [store]
  exact (ExitKeep.of_kept (StdoutWrite.installedFrame _)).trans ((ExitKeep.phase io.pending).trans
    (io.effect.exitKeep.trans ((ExitKeep.phase io.resumed).trans (toInner.trans body.exitKeep))))

theorem WriterCase.exitKeep {first a o rs} (p : WriterCase.post first a o rs) :
    ExitKeep (WriterCase.caller first a).mem o.store := by
  cases first
  · exact WriteRequest.Post.exitKeep p
  · exact StdoutWrite.Post.exitKeep p

end ProvableZdr.Llama2c.Musl.Stdio
