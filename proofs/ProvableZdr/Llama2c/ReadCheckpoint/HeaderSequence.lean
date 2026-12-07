import ProvableZdr.Llama2c.ReadCheckpoint.FinalItems

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The five checkpoint return states, all tied to one opener, release
inode and backing-page table. -/
structure HeaderSequence where
  opened : State
  above : Nat
  initial : KernelState
  inode : FileId
  pages : ReadFileVector.Pages
  body : List UInt8

namespace HeaderSequence

abbrev magic (s : HeaderSequence) := FirstWord s.opened s.above s.initial s.inode s.pages s.body
abbrev version (s : HeaderSequence) := VersionWord s.magic s.above s.initial s.inode s.pages s.body
abbrev config (s : HeaderSequence) := ConfigItem s.version s.above s.initial s.inode s.pages s.body
abbrev classifier (s : HeaderSequence) := ClassifierItem s.config s.above s.initial s.inode s.pages s.body
abbrev groupSize (s : HeaderSequence) := GroupItem s.classifier s.above s.initial s.inode s.pages s.body

end HeaderSequence

/-- The caller's saved pointers and the stack slot reused after each call. -/
structure ReaderRegs (start finish : Regs) (rsp : Ptr) : Prop where
  slotEq : rsp=slot start
  rbp : word finish 5=word start 5
  config : word finish 12=word start 12
  size : word finish 13=word start 13
  data : word finish 14=word start 14
  fd : word finish 15=word start 15
  control : savedControls finish=savedControls start

namespace ReaderRegs
theorem refl (v : Regs) : ReaderRegs v v (slot v) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem move {u v w rsp changed} (h : ReaderRegs u v rsp) (m : RegistersKeptBut changed v w)
    (stable : ∀ i∈[5,12,13,14,15,39,53], i∉changed) : ReaderRegs u w rsp := by
  have get (i : Fin X86Proofs.Lift.Reg.count) (hi : i.val∈[5,12,13,14,15,39,53]) :
      word w i.val i.isLt=word v i.val i.isLt := congrArg (X86Proofs.Lift.Value.get 64) (m.get i.val i.isLt (stable _ hi))
  refine ⟨h.slotEq,(get 5 (by decide)).trans h.rbp,(get 12 (by decide)).trans h.config,
    (get 13 (by decide)).trans h.size,(get 14 (by decide)).trans h.data,(get 15 (by decide)).trans h.fd,?_⟩
  apply Eq.trans _ h.control
  unfold savedControls; rw [m.get 53 (by decide) (stable 53 (by decide)),m.get 39 (by decide) (stable 39 (by decide))]

theorem returned {u} {c : Call} {o : Out} (h : ReaderRegs u c.args c.rsp) (post : c.Returns o) :
    ReaderRegs u o.values (slot o.values) := by
  obtain ⟨_,sp,_,bp,r12,r13,r14,r15,ctrl⟩ := post
  have rsp : slot o.values=c.rsp := by unfold slot; rw [sp]; bv_omega
  exact ⟨rsp.trans h.slotEq,bp.trans h.rbp,r12.trans h.config,r13.trans h.size,r14.trans h.data,r15.trans h.fd,ctrl.trans h.control⟩
end ReaderRegs

def FromOpen (s : HeaderSequence) (v : Regs) (rsp : Ptr) (m : KernelData) : Prop :=
  ∃ first k log, s.opened first k log ∧ word first 0≠0 ∧ ReaderRegs first v rsp ∧ Memory.space m=Memory.space k

private theorem originReturn {s above initial inode pages body pos pc site v m log}
    (out : ItemResult above initial inode pages body pos pc site v m log) (ok : word v 0=1)
    (enter : ∀ c prior, site c prior → FromOpen s c.args c.rsp c.mem) : FromOpen s v (slot v) m := by
  obtain ⟨c,prior,suffix,located,it,_,post⟩ := out
  obtain ⟨first,k,log,op,nz,regs,view⟩ := enter _ _ located
  exact ⟨first,k,log,op,nz,regs.returned post.1,((it.completed post ok).1.view).trans view⟩

theorem FromOpen.mov {s v m rsp w m' rsp' changed} (h : FromOpen s v rsp m)
    (move : RegistersKeptBut changed v w) (stable : ∀ i∈[5,12,13,14,15,39,53], i∉changed)
    (sp : rsp'=rsp) (view : Memory.space m'=Memory.space m) : FromOpen s w rsp' m' := by
  obtain ⟨first,k,log,op,nz,regs,old⟩ := h
  exact ⟨first,k,log,op,nz,sp ▸ regs.move move stable,view.trans old⟩

theorem FromOpen.test {s v m w changed} (h : FromOpen s v (slot v) m) (t : RegistersKeptBut changed v w)
    (stable : ∀ i∈[4,5,12,13,14,15,39,53], i∉changed) : FromOpen s w (slot w) m :=
  h.mov t (fun i hi => stable i (.tail _ hi))
    (congrArg (fun a : X86Proofs.Lift.Value => a.get 64-8) (t.get 4 (by decide) (stable 4 (by decide)))) rfl

theorem HeaderSequence.groupOrigin {s : HeaderSequence} {v m log} (group : s.groupSize v m log) (ok : word v 0=1) :
    FromOpen s v (slot v) m := by
  apply originReturn group ok
  intro c prior located
  obtain ⟨_,v,m,w,args,prev,ok,t,mv,rfl⟩ := located
  apply FromOpen.mov _ mv.2.2.2.2.2 (by decide) mv.2.2.2.2.1 (KeptBytes.space (KeptBytes.store ..))
  apply FromOpen.test _ t (by decide)
  apply originReturn prev ok
  intro c prior located
  obtain ⟨_,v,m,w,args,prev,ok,t,mv,rfl⟩ := located
  apply FromOpen.mov _ mv.2.2.2.2.2 (by decide) mv.2.2.2.2.1 (KeptBytes.space (KeptBytes.store ..))
  apply FromOpen.test _ t (by decide)
  apply originReturn prev ok
  intro c prior located
  obtain ⟨_,v,m,w,x,args,prev,ok,t,t',mv,rfl⟩ := located
  apply FromOpen.mov _ mv.2.2.2.2.2 (by decide) mv.2.2.2.2.1 (KeptBytes.space (KeptBytes.store ..))
  apply FromOpen.test _ t' (by decide)
  apply FromOpen.test _ t (by decide)
  apply originReturn prev ok
  intro c prior located
  obtain ⟨_,v,m,w,x,args,prev,ok,t,t',mv,rfl⟩ := located
  apply FromOpen.mov _ mv.2.2.2.2.2 (by decide) mv.2.2.2.2.1 (KeptBytes.space (KeptBytes.store ..))
  apply FromOpen.test _ t' (by decide)
  apply FromOpen.test _ t (by decide)
  apply originReturn prev ok
  intro c prior located
  obtain ⟨_,v,m,w,args,op,nz,t,mv,rfl⟩ := located
  apply FromOpen.mov _ mv.2.2.2.2.2.2 (by decide) mv.2.2.2.2.2.1 (KeptBytes.space (KeptBytes.store ..))
  apply FromOpen.test _ t (by decide)
  exact ⟨v,m,prior,op,nz,ReaderRegs.refl v,rfl⟩


namespace HeaderSequence

theorem groupMap {s : HeaderSequence} {v m rs} (out : s.groupSize v m rs) (ok : word v 0=1) :
    ∃ first k prior, s.opened first k prior ∧ word first 0≠0 ∧ Memory.space m=Memory.space k := by
  obtain ⟨first,k,prior,op,nz,_,view⟩ := s.groupOrigin out ok
  exact ⟨first,k,prior,op,nz,view⟩

end HeaderSequence

theorem AtEntry.openedGS {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (op : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (ok : word v 0≠0) (wr : Writable code c.mem 0x417324 4) : Writable code m 0x417324 4 := by
  have mem : ((0x417324 : Ptr),4)∈openKeep (atFopen c) (above+96) := by
    unfold openKeep openStaticKeep; simp
  have rd := entry.heap.keepMapped _ mem
  have win : Window c.mem 0x417328 4 0 := ⟨by decide,by decide,rd,wr,entry.heap.window.injective⟩
  have foreign : FileHeap.Foreign E (0x417328-BitVec.ofNat 64 4) (4+0) :=
    ⟨_,entry.layout.dataSeg,by decide,by decide⟩
  exact (entry.openedWindow op ok win foreign).write

end ProvableZdr.Llama2c.ReadCheckpoint
