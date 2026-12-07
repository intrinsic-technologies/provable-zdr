import ProvableZdr.Llama2c.Compute.Matmul.Arithmetic
import ProvableZdr.Llama2c.Compute.Matmul.Dot

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open Forward (Weight)

/-- The descriptors and four arrays seen by one release matrix-vector product. -/
structure Buffers where
  f : Weight
  layer : Nat
  file : BitVec 64
  inputQ : BitVec 64
  inputS : BitVec 64
  inputDesc : BitVec 64
  weightDesc : BitVec 64
  sp : BitVec 64

def Buffers.weightQ (b : Buffers) := b.file + BitVec.ofNat 64 (b.f.tensor b.layer)
def Buffers.weightS (b : Buffers) := b.file + BitVec.ofNat 64 (b.f.tensor b.layer + b.f.values)

structure GroupMem (b : Buffers) (m : KernelData) : Prop where
  layer : b.layer < b.f.layers
  file : Readable m b.file Spec.Llama2c.ckptLen
  inputQ : Readable m b.inputQ b.f.cols
  inputS : Readable m b.inputS (4*(b.f.cols/64))
  stack : ∀ (off width : Nat), off ≤ 72 → width ≤ off → Readable m (b.sp-BitVec.ofNat 64 off) width
  pointers : memLoad m (b.sp-64) 64 = b.inputDesc ∧ memLoad m (b.sp-56) 64 = b.weightDesc
  inputDesc : Readable m b.inputDesc 8
  weightDesc : Readable m b.weightDesc 8
  inputPtr : memLoad m b.inputDesc 64 = b.inputQ
  weightPtr : memLoad m b.weightDesc 64 = b.weightQ
  cutoff : memLoad m (b.sp-44) 32 = 63
  limit : memLoad m (b.sp-48) 32 = BitVec.ofNat 32 (b.f.cols-64)
  scales : memLoad m (b.sp-72) 64 = b.inputS

theorem GroupMem.groups {b m r g} (p : GroupMem b m) (row : r < b.f.rows) (group : g < b.f.cols/64) :
    Readable m (b.weightQ+BitVec.ofNat 64 (b.f.qGroup r g)) 64 ∧
    Readable m (b.inputQ+BitVec.ofNat 64 (64*g)) 64 ∧
    Readable m (b.weightS+BitVec.ofNat 64 (4*(r*(b.f.cols/64)+g))) 4 ∧
    Readable m (b.inputS+BitVec.ofNat 64 (4*g)) 4 := by
  obtain ⟨q,s⟩ := b.f.groupInFile p.layer row group
  constructor
  · simpa only [Buffers.weightQ,BitVec.ofNat_add,BitVec.add_assoc] using q.read p.file
  constructor
  · exact (show Forward.Fits (64*g) 64 b.f.cols from ⟨by decide,by omega⟩).read p.inputQ
  constructor
  · simpa only [Buffers.weightS, Weight.scaleCell,BitVec.ofNat_add,BitVec.add_assoc] using s.read p.file
  · exact (show Forward.Fits (4*g) 4 (4*(b.f.cols/64)) from ⟨by decide,by omega⟩).read p.inputS

/-- Indices at block 7 and the controls carried over each group. -/
structure GroupRegs (b : Buffers) (row group : Nat) (v : Regs) : Prop where
  sp : word v 4 = b.sp
  bx : word v 3 = BitVec.ofNat 64 (64*group)
  bp : word v 5 = BitVec.ofNat 64 (b.f.qGroup row group)
  si : word v 6 = 64
  r8 : word v 8 = 64
  r12 : word v 12 = 64
  r13 : word v 13 = b.weightS

theorem GroupRegs.kept {b r g v w} (p : GroupRegs b r g v) (keep : Keep v w)
    (si : w[6] = v[6]) (r8 : w[8] = v[8]) : GroupRegs b r g w :=
  ⟨(congrArg (Value.get 64) keep.2.1).trans p.sp,(congrArg (Value.get 64) keep.1).trans p.bx,
   (congrArg (Value.get 64) keep.2.2.1).trans p.bp,(congrArg (Value.get 64) si).trans p.si,
   (congrArg (Value.get 64) r8).trans p.r8,(congrArg (Value.get 64) keep.2.2.2.1).trans p.r12,
   (congrArg (Value.get 64) keep.2.2.2.2.1).trans p.r13⟩

/-- EAX and EDI are scratch copies of the two byte offsets for the signed divisions. -/
structure DivRegs (b : Buffers) (r g : Nat) (v : Regs) : Prop where
  ax : (word v 0).setWidth 32 = BitVec.ofNat 32 (b.f.qGroup r g)
  di : (word v 7).setWidth 32 = BitVec.ofNat 32 (64*g)

end ProvableZdr.Llama2c.Compute.Matmul
