import ProvableZdr.Llama2c.Musl.Stdio.FopenPublic
import ProvableZdr.Llama2c.Musl.Stdio.StackInv
import ProvableZdr.Llama2c.Musl.Stdio.FcloseDescriptor

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem phaseInv {k m tid s H fs phase} (step : PhaseChanged k m tid) (cur : k.current=some tid)
    (inv : StdioInv s (FileHeap.owns H) fs phase k) : StdioInv s (FileHeap.owns H) fs phase m := by
  have mem := step.memory cur
  apply inv.ofMemory mem.1 mem.2 (fun _ _ d => phaseDescriptor step cur d)
  · exact congrArg (fun ts => ts.get? s.pty) (congrArg KernelData.ttys step.eq_tasks)
  · exact fun _ _ owned => owned

theorem Reply.preserve {a tid e raw m s H fs phase} (h : Reply a tid e raw m)
    (inv : StdioInv s (FileHeap.owns H) fs phase (input a.caller)) : StdioInv s (FileHeap.owns H) fs phase m := by
  have start := phaseInv h.before (h.before.current.symm.trans h.current) inv
  obtain ⟨k,out,after_⟩ := h.result
  have frame := memory out
  apply phaseInv after_ (frame.1.trans h.current)
  apply start.ofMemory frame.2.2.2.2.2 frame.2.2.2.1
  · intro fd target d
    rcases out with ⟨_,_,rfl⟩|⟨_,_,old,_⟩
    · exact d
    · exact old _ _ d
  · rcases out with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> rfl
  · exact fun _ _ owned => owned

abbrev childWrites (c : Call) (v : Regs) : List Range := [(word v 4-8,8),(slot c (6 : Slot),8)]

theorem Child.frame {c inner v m token} (h : Child c inner (spilled v m) token) : KeptBytes m inner.mem (childWrites c v) := by
  rw [h.mem]
  exact (KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)

/-- At a close of a regular file only the selected descriptor disappears.
All of the represented FILEs use surviving descriptors. -/
theorem closeInv {k dst : KernelData} {args inode s H fs phase}
    (out : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (live : DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode))
    (std : ∀ d∈([0,1,2] : List Nat), d≠(args.arg1.setWidth 32).toNat)
    (heap : ∀ f∈fs, f.kind.fd≠(args.arg1.setWidth 32).toNat)
    (inv : StdioInv s (FileHeap.owns H) fs phase k) : StdioInv s (FileHeap.owns H) fs phase dst := by
  obtain ⟨cur,tasks,spaces,back⟩ := out.kept nk
  have lookup : dst.task?=k.task? := by funext id; unfold KernelData.task?; rw [tasks]
  have select : dst.currentSpace?=k.currentSpace? := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,KernelData.space?,cur,lookup,spaces]
  have other {fd target} (d : DescriptorIs k fd target) (ne : fd≠(args.arg1.setWidth 32).toNat) (fixed : Mallocng.StaticTarget target) :=
    Fclose.descriptorAfterClose out nk (Close.readyOfFile live nk) live d ne fixed
  exact inv.ofMemoryLive select back
    (fun fd member => other (inv.staticFds fd member) (std fd member) (.inr (.inl ⟨_,rfl⟩)))
    (fun f member => other (inv.heapFiles f member).2.2.2 (heap f member) (FileHeap.kindStatic _ _ _ _))
    (congrArg (fun ts => ts.get? s.pty) (close_outcome_resources nk out).2.2) (fun _ _ h => h)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
