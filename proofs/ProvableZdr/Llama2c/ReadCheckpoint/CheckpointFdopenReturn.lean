import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic
import ProvableZdr.Mallocng.ScratchDepth.Interior.FirstFileRestart

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser
open LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Mallocng.ScratchDepth Img

/-- Pop the actual FILE malloc frame to fdopen block 3. The mapped owner and
    tight frame belong to the same heap and output as the native return tag. -/
theorem checkpointFdopenFirstRet {tid} {a : Fdopen.Context} {v mid rs}
    (entry : OpenEntry.Entry a.caller) (live : OpenEntry.Live a.caller true v)
    (post : (firstFileSpec (FileHeap.rule tid)).post (a.heap v) mid rs)
    (stack : List (Frame KernelData)) :
    Thread.ret image (OpenEntry.calledFrame true :: stack) mid =
        .next (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store stack) ∧
    ∃ H, HeapPost (a.heap v) mid H 720 ∧
      ((word mid.values 0 = 0 ∧ H.allocs = a.H.allocs) ∨
        NewAlloc a.E mid.store a.H H (word mid.values 0) 1264 ∧
          ∀ d : HeapCall, d.H = H → Free.MappedAllocation d (word mid.values 0)) := by
  obtain ⟨_,H,heap,_,result⟩ := post
  constructor
  · have pc : (a.heap v).call.ret = OpenEntry.calledPC true := Fdopen.mallocPC entry live
    unfold OpenEntry.calledFrame
    rw [Thread.ret_call,heap.returns.1,pc,ite_eq_left (by decide),Thread.enter_of_func (OpenEntry.lookup true)]
    rfl
  · refine ⟨H,heap,result.imp_right ?_⟩
    rintro ⟨fresh,mapped⟩
    have size : (word (a.heap v).call.args 7).toNat = 1264 := by
      change (word v 7).toNat = 1264
      rw [live.di]
      rfl
    exact ⟨size ▸ fresh,(mapped trivial).forFree⟩

end ProvableZdr.Llama2c.ReadCheckpoint
