import ProvableZdr.Llama2c.Musl.Stdio.FclosePublic

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

private theorem tableKept {m m' : KernelData} {ws} (h : KeptBytes m m' ws) : m'.currentFileTable?=m.currentFileTable? := by
  obtain ⟨back,rfl⟩ := h.eq; rfl

/-- At the actual fclose return, the caller's descriptor table has precisely
the closed fd erased, including after the release allocator's kernel steps. -/
theorem Outcome.table {a tid o rs} (out : Outcome a tid o rs) :
    o.store.currentFileTable?=a.caller.mem.currentFileTable?.map (·.erase (BitVec.ofNat 32 a.kind.fd).toNat) := by
  obtain ⟨_,_,_,mid,records,_,w,inner,result,H',_,closed,hook,heap,store,_⟩ := out
  obtain ⟨_,freeFrame⟩ := releaseFrame hook
  have endTable : result.store.currentFileTable?=inner.mem.currentFileTable? :=
    heap.frame.currentFileTable
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  obtain ⟨_,_,before,answers,id,args,k,m,_,cur,phase,_,_,_,_,_,table,_,_,_,_,midStore,_⟩ := post
  have preTable : cb.mem.currentFileTable?=a.caller.mem.currentFileTable? := by
    rw [close.mem]
    apply (tableKept (KeptBytes.store _ _ _)).trans
    apply (tableKept ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _))).trans
    rw [flush.mem]
    exact tableKept ((Fflush.pushFrame a.caller).trans (KeptBytes.store _ _ _))
  have initial := (Close.phase_table phase (phase.current.symm.trans cur)).trans ((tableKept (Close.spillFrame cb)).trans preTable)
  rw [store,endTable,tableKept freeFrame,midStore]
  apply (tableKept (KeptBytes.store m (cb.rsp-16) (0x40ef27 : Ptr))).trans
  exact table.trans (congrArg (fun tab : Option FileTable => tab.map (·.erase (BitVec.ofNat 32 a.kind.fd).toNat)) initial)

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
