import ProvableZdr.Llama2c.Musl.Fn.QsortRepairData

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- The argument words as read at child entry, including the 32-bit read of
the pushed 64-bit trusty flag and the exact return PC. -/
structure Pushed (c : Call) (off mask : Nat) (trust : Bool) (pc : BitVec 64) (m : KernelData) : Prop where
  low : memLoad m (stackAt c 1448) 64=BitVec.ofNat 64 mask
  high : memLoad m (stackAt c 1456) 64=0
  trusty : memLoad m (stackAt c (off+8)) 32=if trust then 1 else 0
  sizes : memLoad m (stackAt c (off+16)) 64=(header c).sp+64
  ret : memLoad m (stackAt c off) 64=pc

theorem repairWords {c m W} (stk : Stack c) (before : KeptBytes c.mem m W) (u mask final_) :
    let z := repairMem c u mask m final_
    Pushed c 1376 mask false (repairPC final_) z ∧ Spills (header c) u z := by
  let z := repairMem c u mask m final_
  let xs := repairArgs c mask++repairSpills c u final_
  have load (o n : Nat) (off : o<2296) (len : o+n/8≤2296)
      (ok : ∀ x ∈ xs, StackStore.valid x ∧ StackStore.compatible o n x) :
      memLoad z (stackAt c o) n=StackStore.value o n xs (memLoad m (stackAt c o) n) :=
    StackStore.load stk before o n off len xs ok
  have frame := before.trans (StackStore.frame c xs m)
  have ready (o n : Nat) (off : o<2296) (len : o+n≤2296) :
      Readable z (stackAt c o) n := frame.readable (stk.readAt off len)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact (load 1448 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])).trans (BitVec.setWidth_eq ..)
  · exact load 1456 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])
  · rw [←StackStore.lowDword]
    rw [load 1384 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])]
    rfl
  · exact (load 1392 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])).trans (BitVec.setWidth_eq ..)
  · exact (load 1376 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])).trans (BitVec.setWidth_eq ..)
  · constructor
    · rw [show (header c).sp+44=stackAt c 1444 from headerAt c 44]; exact ready 1444 4 (by decide) (by decide)
    · rw [show (header c).sp+44=stackAt c 1444 from headerAt c 44]
      exact (load 1444 32 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])).trans (BitVec.setWidth_eq ..)
    · rw [show (header c).sp+32=stackAt c 1432 from headerAt c 32]; exact ready 1432 8 (by decide) (by decide)
    · rw [show (header c).sp+32=stackAt c 1432 from headerAt c 32]
      exact (load 1432 64 (by decide) (by decide) (by simp [xs,repairArgs,repairSpills,StackStore.valid,StackStore.compatible])).trans (BitVec.setWidth_eq ..)

end ProvableZdr.Llama2c.Qsort
