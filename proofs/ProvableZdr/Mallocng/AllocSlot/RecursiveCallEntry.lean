import ProvableZdr.Mallocng.AllocSlot.MetaCall
import ProvableZdr.Mallocng.AllocSlot.NestedClass

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes)

def recursiveSpills (v : Regs) (m : KernelData) :=
  memStore (memStore m (word v 4+24) (word v 2)) (word v 4+16) ((word v 7).setWidth 32)

def recursiveWrites (v : Regs) : List ProvableZdr.Llama2c.Range :=
  [(word v 4+24,8),(word v 4+16,4),(word v 4-8,8)]

theorem recursiveCall_kept (v : Regs) (m : KernelData) : KeptBytes m (nestedCallMem v m) (recursiveWrites v) :=
  ((KeptBytes.store m (word v 4+24) (word v 2)).trans
    (KeptBytes.store _ (word v 4+16) ((word v 7).setWidth 32))).trans
      (KeptBytes.store _ (word v 4-8) (0x4073cd:BitVec 64))

structure RecursiveCallRegs (v u : Regs) : Prop where
  rsp : word u 4=word v 4-8
  kept : ∀ j (hj : j<Reg.count), j≠4 → u[j]=v[j]

theorem RecursiveCallRegs.word {v u : Regs} (h : RecursiveCallRegs v u) (j : Nat)
    (hj : j<Reg.count := by decide) (off : j≠4 := by decide) : word u j hj=word v j hj :=
  congrArg (Value.get 64) (h.kept j hj off)

end ProvableZdr.Mallocng.AllocSlot
