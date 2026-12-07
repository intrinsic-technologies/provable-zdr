import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointToldHeap
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSequence

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng FileReader

private theorem HeaderReads.readerRegs {α : Type} {obs : KernelState → Decision → List α}
    {first base above initial id pages body pos d log start}
    (walk : HeaderReads obs first base above initial id pages body pos d log)
    (saved : ReaderRegs start first.args first.rsp) : ReaderRegs start d.args d.rsp := by
  induction walk with
  | start => exact saved
  | @read c prior pos o rs d nextPos pc _ it post _ _ push ih =>
    obtain ⟨w,_,_,_,_,_,_,regs,kept,move,_⟩ := push
    have after := (ih.returned (TimerItem.returnedABI post).1).move kept (by decide)
    have sp : d.rsp = slot o.values := move.2.2.2.2.1.trans (congrArg (fun p : Ptr => p-8) regs.rsp)
    exact sp ▸ after.move move.2.2.2.2.2 (by decide)

/-- Every public call between fopen's return and the size store keeps the
    reader's saved pointers. The selected space stays the same throughout. -/
theorem FileReader.ToldAt.frame {l p pages above α obs base acc out}
    (seen : ToldAt (l:=l) (α:=α) p pages above obs base acc out) :
    ∃ n o r, p.openResult n o r ∧ word o.values 0 ≠ 0 ∧ ReaderRegs o.values out.values (slot out.values) ∧
      Memory.space out.store = Memory.space o.store := by
  obtain ⟨n,o,r,c,tell,before,rt,opened,nz,first,walk,rtell,_,_,_,_,told,_⟩ := seen
  obtain ⟨prior,d,group,rg,rs,reads,it,_,fread,route,_⟩ := walk
  obtain ⟨w,args,seek,mid,tArgs,test,_,move,callee,seekReady,sought,callTell,tcallee⟩ := route
  obtain ⟨w₀,test₀,move₀,m₀⟩ := first
  have fstSp : c.rsp = slot o.values := move₀.2.2.2.2.2.1.trans
    (congrArg (fun v : Value => v.get 64-8) (test₀.get 4 (by decide) (by decide)))
  have g := reads.readerRegs (fstSp ▸ (((ReaderRegs.refl o.values).move test₀ (by decide)).move move₀.2.2.2.2.2.2 (by decide)))
  have soughtSp : seek.caller.rsp = slot group.values := callee ▸ move.2.2.2.1.trans
    (congrArg (fun v : Value => v.get 64-8) (test.get 4 (by decide) (by decide)))
  have seekRegs : ReaderRegs o.values seek.caller.args seek.caller.rsp := by
    rw [soughtSp,callee]
    exact (((g.returned (TimerItem.returnedABI fread).1).move test (by decide)).move move.2.2.2.2 (by decide))
  have tellRegs : ReaderRegs o.values tell.caller.args tell.caller.rsp := by
    rw [tcallee]
    change ReaderRegs o.values tArgs (word tArgs 4)
    rw [callTell.2.1]
    exact (seekRegs.returned sought.1.1).move callTell.2.2 (by decide)
  refine ⟨n,o,r,opened,nz,tellRegs.returned told.1.1,?_⟩
  calc
    Memory.space out.store = _ := (TimerReader.tellOffset told.1).view
    _ = Memory.space mid.store := tcallee ▸ (KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)).space
    _ = _ := (TimerReader.seekOffset seekReady sought.1).view
    _ = Memory.space group.store := callee ▸ (seekFrame w args group.store).space
    _ = _ := (it.returnedState fread).view
    _ = _ := reads.space.1
    _ = Memory.space o.store := m₀ ▸ (KeptBytes.store o.store (slot w₀) (0x401faf : Ptr)).space

end ProvableZdr.Llama2c.ReadCheckpoint
