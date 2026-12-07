import ProvableZdr.Llama2c.Musl.Stdio.FflushReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure EmptyRoom (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  write : drained c.mem (fp c)
  read : consumed c.mem (fp c)

abbrev emptyWrites (c : Call) := ranges c (spills c)++clearWrites (fp c)
abbrev emptyStore (c : Call) := cleared (pushed c) (fp c)

def emptySpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ EmptyRoom c
  post c o := c.Returns o ∧ word o.values 0=0 ∧ o.store=emptyStore c ∧ KeptBytes c.mem o.store (emptyWrites c)

/-- fflush returns zero without a syscall when its nonnull FILE has no
pending input or output. In particular this includes an untouched output
FILE. The return clears all five cursor fields. -/
theorem emptyWithin : SatisfiesWithin image "fflush" emptySpec (fun _ => 29) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  change Call at c
  obtain ⟨t,w,start,front,regs⟩ := enter h.entry []
  have view := (pushFrame c).space
  obtain ⟨x,step,xr⟩ := writeTest regs (WriteRequest.fileAccessOfSpace h.entry.file view) []
  have noWrite : drained (pushed c) (fp c) := by
    unfold drained; rw [pushedField h.entry 40 64 (by decide) (by decide),pushedField h.entry 56 64 (by decide) (by decide)]; exact h.write
  have noRead : consumed (pushed c) (fp c) := by
    unfold consumed; rw [pushedField h.entry 8 64 (by decide) (by decide),pushedField h.entry 16 64 (by decide) (by decide)]; exact h.read
  rw [ite_eq_left noWrite] at step
  obtain ⟨o,ending,abi,zero,store⟩ := clearReturn h.entry (ExitFrame.pushed h.entry h.ret) view xr noRead
  have full := (front.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fflush.counts 2).length≤3))).exec ending
  exact ⟨t,o,start,full,abi,zero,store,store ▸ (pushFrame c).trans (clearFrame _ _)⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
