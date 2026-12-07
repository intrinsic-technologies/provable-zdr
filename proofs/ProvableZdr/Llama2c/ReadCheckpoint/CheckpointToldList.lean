import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointListTravel

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

set_option maxRecDepth 16000 in
/-- The list unlinked by fclose is the very FILE inserted by fdopen. All
    read, seek and tell replies are accounted for by the reached b16 history. -/
theorem FileOrigin.toldList {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (keep : p.a.keep = openKeep p.a.caller 488)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) :
    SingleFileList out.store (word out.values 3) ∧ ListGeometry out.store (word out.values 3) (slot out.values) := by
  obtain ⟨n,o,r,first,tell,_,rt,opened,nz,atFirst,walk,rtell,_,_,_,_,told,_⟩ := seen
  obtain ⟨_,d,group,_,_,reads,it,_,fread,route,_⟩ := walk
  obtain ⟨w,args,seek,mid,tArgs,test,_,move,callee,ready,sought,callTell,tcallee⟩ := route
  obtain ⟨heap,fs,_⟩ := origin.headerHeap entry keep opened nz atFirst reads
  have ep : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
    change memLoad d.mem (word d.args 53) 64 + 52 = _
    rw [fs,heap.errno.2.1,origin.layout.tpEq]; rfl
  have header : SingleFileList d.mem (Fread.fp d) :=
    origin.headerList entry keep opened nz atFirst reads
  have links := SingleFileList.fread (h := header) it fread ep
  have room := (ListGeometry.item it).view (it.returnedState fread).view
  have regs := HeaderRegs.tests test (changed:=[]) (fun _ _ => rfl) (by decide)
  have top := (it.returnSlot fread regs).1
  have sp : seek.caller.rsp = d.rsp := callee ▸ move.2.2.2.1.trans top
  have file : Fseek.fp seek.caller = Fread.fp d := callee ▸
    move.1.trans (regs.file.trans ((TimerItem.returnedABI fread).1.2.2.1.trans it.rbx))
  let pushed := seekFrame w args group.store
  have slotIn : Within (d.rsp,8) (windowRange d.rsp 2208 488) :=
    HeapHere.within room.window ⟨0,by decide,(by decide : 8 ≤ 0+488),by simp⟩
  have seekList : SingleFileList seek.caller.mem (Fseek.fp seek.caller) := by
    rw [file,callee]
    apply links.stores room pushed
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact .inr rfl
    · obtain rfl := List.mem_singleton.mp hx; exact .inl (top ▸ slotIn)
  have seekRoom : ListGeometry seek.caller.mem (Fseek.fp seek.caller) seek.caller.rsp := by
    rw [file,sp,callee]; exact room.view pushed.space
  have afterSeek := seekList.seek ready sought.1 seekRoom
  have atSeek := seekRoom.view (TimerReader.seekOffset ready sought.1).view
  have midSlot : slot mid.values = seek.caller.rsp := by unfold slot; rw [sought.1.1.2.1]; bv_omega
  have tellSp : tell.caller.rsp = seek.caller.rsp := tcallee ▸ callTell.2.1.trans midSlot
  have rbx : word seek.caller.args 3 = Fseek.fp seek.caller := callee ▸
    (congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  have ptr : Ftell.fp tell.caller = Fseek.fp seek.caller := tcallee ▸ callTell.1.trans (sought.1.1.2.2.1.trans rbx)
  let push := KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)
  have atTell : ListGeometry tell.caller.mem (Ftell.fp tell.caller) tell.caller.rsp := by
    rw [ptr,tellSp,tcallee]; exact atSeek.view push.space
  have tellList : SingleFileList tell.caller.mem (Ftell.fp tell.caller) := by
    rw [ptr,tcallee]; apply afterSeek.stores atSeek push
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    left; rw [midSlot,sp]; exact slotIn
  have bx : word out.values 3 = Ftell.fp tell.caller := told.1.1.2.2.1.trans (tcallee ▸
    (congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))).trans callTell.1.symm)
  have slotEq : slot out.values = tell.caller.rsp := by unfold slot; rw [told.1.1.2.1]; bv_omega
  rw [bx,slotEq]
  exact ⟨tellList.tell rtell told.1 atTell,atTell.view (TimerReader.tellOffset told.1).view⟩

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
