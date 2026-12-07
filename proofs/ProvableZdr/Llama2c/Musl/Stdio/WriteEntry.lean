import ProvableZdr.Llama2c.Musl.Stdio.WriteSource
import ProvableZdr.Llama2c.Musl.Stdio.WriteScratch
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

def WritableTty (k : KernelData) (fd : Nat) (id : TtyId) : Prop :=
  ∃ d : TtyFd k fd id, d.descriptor.openFile.writable?.isSome=true

theorem WritableTty.transport {k dst fd id} (h : WritableTty k fd id)
    (table : dst.currentFileTable?=k.currentFileTable?) (opened : dst.openFiles=k.openFiles)
    (ttys : dst.ttys=k.ttys) : WritableTty dst fd id := by
  obtain ⟨d,perm⟩ := h
  let desc : DescriptorContext dst d.table := { d.descriptor with
    openFilePresent := by rw [opened]; exact d.descriptor.openFilePresent }
  refine ⟨⟨d.table,table.trans d.selected,desc,d.number,d.target,d.tty,?_,d.slave,d.blocking⟩,perm⟩
  unfold KernelData.tty?; rw [ttys]; exact d.found

/-- Conditions on the release kernel before the callback makes any stores.
The handler condition is needed at the continuation where the VM reinstalls RIP. -/
structure Environment (c : Call) (fd : BitVec 32) (id : TtyId) : Prop where
  target : WritableTty c.mem fd.toNat id
  quiet : CurrentQuiet c.mem
  handler : ∀ tid, c.mem.current=some tid → ¬HandlerAt c.mem tid 0x40f0d5
  kvm : NoKvm c.mem
  unarmed : NoArmedTimer c.mem

theorem Environment.afterSpills {c fd id} (h : Environment c fd id) :
    WritableTty (prepared c) fd.toNat id ∧ CurrentQuiet (prepared c) ∧
    (∀ tid, (prepared c).current=some tid → ¬HandlerAt (prepared c) tid 0x40f0d5) ∧
    NoKvm (prepared c) ∧ NoArmedTimer (prepared c) := by
  obtain ⟨b,eq⟩ := (frame c).eq
  rw [eq]
  exact ⟨h.target.transport rfl rfl rfl,h.quiet,h.handler,⟨h.kvm.files,h.kvm.vms⟩,h.unarmed⟩

private theorem phaseTable {k dst : KernelData} {tid : Tid} (phase : PhaseChanged k dst tid)
    (cur : k.current=some tid) : dst.currentFileTable?=k.currentFileTable? := by
  obtain ⟨task,p,found,_,_,rfl⟩ := phase
  simp [KernelData.currentFileTable?,KernelData.currentTask?,cur,task?_setTask,found,KernelData.fileTable?]
  rfl

theorem WritableTty.phase {k dst : KernelData} {fd id tid} (h : WritableTty k fd id)
    (ph : PhaseChanged k dst tid) (cur : k.current=some tid) : WritableTty dst fd id := by
  have table := phaseTable ph cur
  obtain ⟨_,_,_,_,_,rfl⟩ := ph
  exact h.transport table rfl rfl

/-- From the actual phase change, recover the syscall operands, descriptor
permission, user bytes and VM readiness in the pending state. -/
theorem Environment.pending {c fd id sp v k tid} (env : Environment c fd id)
    (src : Source c sp) (input : Input c fd) (phase : PhaseChanged (prepared c) k tid)
    (cur : k.current=some tid) (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v) :
    Buffers c k sp (outputBytes c) ∧ WritableTty k ((callArguments v).arg1.setWidth 32).toNat id ∧
      CurrentQuiet k ∧ (¬HandlerAt k tid 0x40f0d5) ∧ k.allKvmReferenced=true ∧ NoArmedTimer k := by
  have initial := phase.current.symm.trans cur
  obtain ⟨sel,bytes⟩ := phase.memory initial
  obtain ⟨target,quiet,handler,kvm,nt⟩ := env.afterSpills
  refine ⟨src.pending input sel bytes,?_,phase.currentQuiet quiet,fun h => handler tid initial (phase.handlerAt.mp h),
    (phase.noKvm kvm).allKvmReferenced,phase.noArmedTimer nt⟩
  have low : (callArguments v).arg1.setWidth 32=fd := by rw [req.descriptor]; rcases input.allowed with rfl|rfl <;> rfl
  rw [low]
  exact target.phase phase initial

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
