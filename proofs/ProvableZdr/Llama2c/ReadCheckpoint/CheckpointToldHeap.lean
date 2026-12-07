import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileHeap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

/-- At ftell's actual return the caller has the initialized heap, the open FILE
    in RBX and its byte length in RAX. The reader will use this stack slot again. -/
structure ToldHeap {l} (p : FileMalloc l) (out : Fdopen.Out) : Prop where
  sp : slot out.values = p.a.caller.rsp
  here : HeapHere p.a.E p.J p.a.tp (closeKeep p.a.caller.rsp 488) out.store (slot out.values) 2208 488
  owned : (word out.values 3, allocationBytes) ∈ p.J.allocs
  fs : word out.values 53 = p.a.tp
  df : out.values[22].get 1 = 0
  size : word out.values 0 = Mmap.lengthWord

private theorem groupSafe {E H tp keep m sp top} (h : HeapHere E H tp keep m sp 2208 top)
    (tpAt : tp = 0x418078) (data : (0x416fa0,0x1220) ∈ E.foreign) : HeapSafe H tp (0x417324,4) := by
  have off : OffHeapRange H ((0x417324 : Ptr),4) := by
    refine ⟨by decide,?_,by unfold NumDisjoint; decide,by unfold NumDisjoint; decide +kernel⟩
    intro r hr
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      (by unfold Within; decide : Within ((0x417324 : Ptr),4) (0x416fa0,0x1220)) (h.inv.1.regionsForeign r hr _ data)
  exact ⟨off.low,fun _ hf => fieldApart h.inv.1.layout off hf,by rw [tpAt]; unfold NumDisjoint; decide⟩

set_option maxRecDepth 16000 in
theorem FileOrigin.toldHeap {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (keep : p.a.keep = openKeep p.a.caller 488)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) : ToldHeap p out := by
  obtain ⟨n,o,r,first,tell,_,rt,opened,nz,firstCall,walk,rtell,_,offset,_,empty,told,_⟩ := seen
  obtain ⟨prior,d,group,rg,rs,reads,it,_,fread,route,_⟩ := walk
  obtain ⟨w,args,seek,mid,tArgs,test,_,move,callee,seekReady,sought,callTell,tcallee⟩ := route
  obtain ⟨h,fs,owned⟩ := origin.headerHeap entry keep opened nz firstCall reads
  have abi := (TimerItem.returnedABI fread).1
  have regs := HeaderRegs.tests test (changed:=[]) (fun _ _ => rfl) (by decide)
  have top := (it.returnSlot fread regs).1
  have hs := it.heapAtReturn fread h fs owned
  have init := initOfAlloc h.inv owned
  have callSp : seek.caller.rsp = d.rsp := callee ▸ move.2.2.2.1.trans top
  have fp : Fseek.fp seek.caller = Fread.fp d := callee ▸ move.1.trans (regs.file.trans (abi.2.2.1.trans it.rbx))
  have heap : HeapHere p.a.E p.J p.a.tp (closeKeep p.a.caller.rsp 488) seek.caller.mem seek.caller.rsp 2208 488 := by
    rw [callSp,callee]
    apply hs.keptSafe init (seekFrame w args group.store)
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact groupSafe hs origin.layout.tpEq origin.layout.dataSeg
    · obtain rfl := List.mem_singleton.mp hr
      rw [top]; exact hs.windowSafe ⟨0,by decide,(by decide : 8 ≤ 0+488),by simp⟩
  have fpOwn := fp ▸ owned
  have soughtHeap := TimerReader.fseekHeap seekReady sought.1 heap fpOwn (origin.layout.tpFile heap.inv fpOwn)
  have midSlot : slot mid.values = seek.caller.rsp := by unfold slot; rw [sought.1.1.2.1]; bv_omega
  have tellSp : tell.caller.rsp = seek.caller.rsp := tcallee ▸ callTell.2.1.trans midSlot
  have rbx : word seek.caller.args 3 = Fseek.fp seek.caller := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  have tellFp : Ftell.fp tell.caller = Fseek.fp seek.caller := tcallee ▸ callTell.1.trans (sought.1.1.2.2.1.trans rbx)
  have heap' : HeapHere p.a.E p.J p.a.tp (closeKeep p.a.caller.rsp 488) tell.caller.mem tell.caller.rsp 2208 488 := by
    rw [tellSp,tcallee]
    apply soughtHeap.keptSafe init (KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr))
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [midSlot]; exact soughtHeap.windowSafe ⟨0,by decide,(by decide : 8 ≤ 0+488),by simp⟩
  have finalHeap := TimerReader.ftellHeap rtell told.1 heap' (tellFp ▸ fpOwn)
  have outSp : slot out.values = tell.caller.rsp := by unfold slot; rw [told.1.1.2.1]; bv_omega
  have tellBx : word tell.caller.args 3 = Ftell.fp tell.caller := tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))).trans callTell.1.symm
  have firstSp : first.rsp = p.a.caller.rsp := by
    obtain ⟨w,tst,mv,_⟩ := firstCall
    have t := mv.2.2.2.2.2.1
    change first.rsp = word w 4-8 at t
    rw [t,show word w 4 = word o.values 4 from congrArg (Value.get 64) (tst.get 4 (by decide) (by decide)),opened.post.1.2.1]
    bv_omega
  have seekFs : word seek.caller.args 53 = p.a.tp := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 53 (by decide) (by decide))).trans
      (regs.fs.trans ((congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans fs))
  have tellFs : word tell.caller.args 53 = p.a.tp := tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 53 (by decide) (by decide))).trans
      ((congrArg Prod.fst sought.1.1.2.2.2.2.2.2.2.2).trans seekFs)
  have seekDf : seek.caller.args[22].get 1 = 0 := by
    rw [callee]
    exact (congrArg (Value.get 1) ((move.2.2.2.2.get 22 (by decide) (by decide)).trans regs.df)).trans
      (TimerItem.returnedABI fread).2
  have tellDf : tell.caller.args[22].get 1 = 0 := tcallee ▸
    (congrArg (Value.get 1) ((callTell.2.2.get 22 (by decide) (by decide)).trans sought.2)).trans seekDf
  refine ⟨outSp.trans (tellSp.trans (callSp.trans (reads.space.2.1.trans firstSp))),outSp ▸ finalHeap,
    (told.1.1.2.2.1.trans (tellBx.trans (tellFp.trans fp))) ▸ owned,
    (congrArg Prod.fst told.1.1.2.2.2.2.2.2.2.2).trans tellFs,(congrArg (Value.get 1) told.2).trans tellDf,?_⟩
  change word out.values 0 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  rw [told.1.2.1,Ftell.logical,ite_eq_left empty,offset]
  have header : Spec.Llama2c.header.length = Spec.Llama2c.hdrLen := by decide +kernel
  have body : l.body.length = Spec.Llama2c.bodyLen := l.ok.bodyOk
  simp [Spec.Llama2c.ckptBytes, Spec.Llama2c.ckptLen, body, header]

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
