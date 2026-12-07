import ProvableZdr.Llama2c.ReadCheckpoint.HeaderHeap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem TimerItem.heapAtReturn {c above initial id pages body pos E H tp keep o rs}
    (it : TimerItem c above initial id pages body pos) (post : Fread.Timer.regularSpec.post c o rs)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (fs : word c.args 53 = tp) (own : (Fread.fp c,allocationBytes) ∈ H.allocs) :
    HeapHere E H tp keep o.store c.rsp 2208 above := by
  have live := it.returnedState post
  exact heapSurvives h (initOfAlloc h.inv own) (it.frameAtReturn post) (freadWritesSafe it.room it.state h fs own)
    live.view (live.tree.trans it.state.tree.symm) live.sys

/-- The same initialized FILE allocation survives every requested header read,
    the native replies and each following reader CALL. -/
theorem HeaderReads.heap {α : Type} {obs : KernelState → Decision → List α} {first base above initial id pages body pos c log}
    (walk : HeaderReads obs first base above initial id pages body pos c log)
    {E H tp keep} (h : HeapHere E H tp keep first.mem first.rsp 2208 above)
    (fs : word first.args 53 = tp) (own : (Fread.fp first,allocationBytes) ∈ H.allocs) :
    HeapHere E H tp keep c.mem c.rsp 2208 above ∧ word c.args 53 = tp ∧ (Fread.fp c,allocationBytes) ∈ H.allocs := by
  induction walk with
  | start => exact ⟨h,fs,own⟩
  | @read c prior pos o rs d nextPos pc past item read one order push ih =>
    obtain ⟨previous,fs',owned⟩ := ih
    obtain ⟨_,rsp,file⟩ := push.space item read
    obtain ⟨w,_,_,_,_,_,_,regs,keepRegs,move,mem⟩ := push
    obtain ⟨slotEq,_⟩ := item.returnSlot read regs
    have ret := item.heapAtReturn read previous fs' owned
    have fr : KeptBytes o.store d.mem [(slot w,8)] := mem ▸ KeptBytes.store ..
    refine ⟨rsp ▸ ret.keptSafe (initOfAlloc previous.inv owned) fr ?_,?_,file ▸ owned⟩
    · intro x hx; obtain rfl := List.mem_singleton.mp hx
      rw [slotEq]
      exact ret.windowSafe ⟨0,by decide,by simpa using Nat.le_trans (by decide : 8 ≤ 96) item.localsFit,by simp⟩
    · exact (congrArg (Value.get 64) ((move.2.2.2.2.2.get 53 (by decide) (by decide)).trans
        (keepRegs.get 53 (by decide) (by decide)))).trans ((congrArg Prod.fst (TimerItem.returnedABI read).1.2.2.2.2.2.2.2.2).trans fs')

end ProvableZdr.Llama2c.ReadCheckpoint
