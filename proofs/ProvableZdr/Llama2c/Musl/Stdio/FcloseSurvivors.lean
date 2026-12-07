import ProvableZdr.Llama2c.Musl.Stdio.FcloseDescriptor
import ProvableZdr.Llama2c.Musl.Stdio.FopenTrace

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

private theorem descriptorStored {m k ws fd target} (h : KeptBytes m k ws) (d : DescriptorIs m fd target) :
    DescriptorIs k fd target := by
  obtain ⟨_,eq⟩ := h.eq; obtain ⟨t,e,f,sel,slot,found,target⟩ := d
  rw [eq]; exact ⟨t,e,f,sel,slot,found,target⟩

theorem Close.Post.survives {a o rs fd target} (h : Close.Post a o rs) (ready : Close.Ready a)
    (other : DescriptorIs a.caller.mem fd target) (ne : fd≠a.fd.toNat) (static : Mallocng.StaticTarget target) : DescriptorIs o.store fd target := by
  obtain ⟨_,_,before,_,tid,args,k,m,_,cur,ph,_,arg,_,eff,back,_,_,_,_,_,store,_⟩ := h
  have init := Close.spillFrame a.caller
  have preCur := ph.current.symm.trans cur
  have seen := Fopen.phaseDescriptor ph preCur (descriptorStored init other)
  have live := Fopen.phaseDescriptor ph preCur (descriptorStored init ready.live)
  have id : (args.arg1.setWidth 32)=a.fd := by rw [arg]; rcases ready.allowed with h|h <;> rw [h] <;> rfl
  rw [←id] at live ne
  have nk : NoKvm before.external := ph.noKvm (by
    obtain ⟨_,eq⟩ := init.eq; rw [eq]; exact ⟨ready.kvm.files,ready.kvm.vms⟩)
  have next := descriptorAfterClose eff nk (Close.readyOfFile live nk) live seen ne static
  have resumed := Fopen.phaseDescriptor back ((eff.kept nk).1.trans cur) next
  rw [store]; exact descriptorStored (KeptBytes.store _ _ _) resumed

/-- Every surviving stdio descriptor still names its original static target
at fclose return, including across allocator timer expiry. -/
theorem Outcome.descriptor {a tid o rs fd target} (out : Outcome a tid o rs) (ready : Ready a)
    (entry : DescriptorIs a.caller.mem fd target) (keep : fd≠(BitVec.ofNat 32 a.kind.fd).toNat) (type_ : Mallocng.StaticTarget target) :
    DescriptorIs o.store fd target := by
  obtain ⟨_,_,_,mid,_,_,v,inner,result,H',_,closed,hook,heap,store,_⟩ := out
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  have survivor := Close.Post.survives post (ready.close f cb flush close) (descriptorStored (flushFrame flush close) entry) keep type_
  rw [store]
  exact FileHeap.descriptors heap.frame fd type_ (descriptorStored (releaseRangesFrame hook) survivor)

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
