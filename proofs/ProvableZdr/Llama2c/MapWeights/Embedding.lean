import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.Compute.Matmul.Arithmetic
import ProvableZdr.Llama2c.Compute.Forward.Rope.Controls
import ProvableZdr.Llama2c.Img.Evals21

namespace ProvableZdr.Llama2c.MapWeights.Embedding
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute Compute.Forward Img.Fn.memory_map_weights
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 12000

abbrev size : Nat := 131072000
def byteAt (q : BitVec 64) (i : Nat) := q+BitVec.ofNat 64 i
def scalarAt (a : BitVec 64) (i : Nat) := a+BitVec.ofNat 64 (4*i)

/-- The two binary32 SSE operations applied to a signed int8 and its
    group-of-64 scale. The input can have any IEEE bit pattern. -/
def value (q : BitVec 8) (scale : BitVec 32) :=
  movsStoreSpec 32 (mulsSpec 32 0x1f80 (cvtsi2sSpec 32 32 0x1f80 0 (q.signExtend 32)) scale)

def sample (m : KernelData) (q scale : BitVec 64) (i : Nat) :=
  value (memLoad m (byteAt q i) 8) (memLoad m (scalarAt scale (i/64)) 32)

structure Cursor (v : Regs) (q scale out : BitVec 64) (i : Nat) : Prop where
  byte : word v 3=q
  scales : word v 8=scale
  output : word v 7=out
  groupSize : word v 5=64
  count : word v 13=BitVec.ofNat 64 size
  index : word v 1=BitVec.ofNat 64 i
  control : mxcsrControlBits (v[39].get 32)=mxcsrControlBits 0x1f80

private theorem convert {mx : BitVec 32} (ctrl : mxcsrControlBits mx=mxcsrControlBits 0x1f80)
    (q : BitVec 32) : cvtsi2sSpec 32 32 mx 0 q=cvtsi2sSpec 32 32 0x1f80 0 q := by
  unfold cvtsi2sSpec; rw [Rope.intWidthControl (Or.inl rfl) ctrl]

private theorem multiply {mx : BitVec 32} (ctrl : mxcsrControlBits mx=mxcsrControlBits 0x1f80)
    (x : BitVec 128) (s : BitVec 32) : mulsSpec 32 mx x s=mulsSpec 32 0x1f80 x s := by
  unfold mulsSpec; rw [Rope.arithWidthControl (Or.inl rfl) ctrl]

theorem one {v q scale out i} (cur : Cursor v q scale out i) (hi : i<size) (m : KernelData) (s : Frames)
    (rq : Readable m (byteAt q i) 1) (rs : Readable m (scalarAt scale (i/64)) 4)
    (wr : Writable Img.image.code m (scalarAt out i) 4) :
    ∃ w, (block 7 (b7 π) v m s).blockStep Img.image =
      .next (if i+1=size then block 8 (b8 π) w (memStore m (scalarAt out i) (sample m q scale i)) s
        else block 7 (b7 π) w (memStore m (scalarAt out i) (sample m q scale i)) s) ∧
      Cursor w q scale out (i+1) ∧ RegistersKeptBut [0,1,2,19,23,39] v w := by
  have small : i<2^31 := by change i<131072000 at hi; omega
  have top := Matmul.div64 small
  dsimp only at top
  obtain ⟨div,quot⟩ := top
  have sx : cbwSpec 64 (BitVec.ofNat 32 (i/64))=BitVec.ofNat 64 (i/64) := Matmul.signExtendIndex (by omega)
  have count := cur.count
  have mx := cur.control
  have inc : BitVec.ofNat 64 i+1=BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add]; rfl
  have narrow : (BitVec.ofNat 64 i).setWidth 32=BitVec.ofNat 32 i := BitVec.setWidth_ofNat_of_le (by decide : 32≤64) i
  have eqn : BitVec.ofNat 64 size=BitVec.ofNat 64 (i+1) ↔ i+1=size := by
    constructor
    · intro e; have n := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at n
      change i<131072000 at hi; change 131072000%2^64=(i+1)%2^64 at n
      change i+1=131072000; omega
    · intro e; rw [e]
  have read := cur.byte
  have index := cur.index
  have gs := cur.groupSize
  have scaleWord := cur.scales
  have output := cur.output
  simp only [word] at read index gs scaleWord output count
  have default' (x : BitVec 6) := (mxcsrControlBits_mxOr (v[39].get 32) x).trans mx
  simp only [byteAt,scalarAt] at rq rs wr
  unfold block
  rw [Thread.blockStep_enter lookup,b7_eval]
  dsimp only
  simp only [index,gs,read,scaleWord,output,count,narrow,show (64:BitVec 64).setWidth 32=64 from rfl,div,quot,sx,
    Matmul.scalarOffset,rq,rs,wr,Rope.maskedControl mx,↓reduceIte,convert mx,multiply (default' _),
    cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,inc]
  by_cases last : i+1=size
  · simp only [ite_eq_left last,ite_eq_right (not_not_intro (eqn.mpr last)),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨?_,by program_kept_but⟩
    constructor <;> first | rfl | assumption | exact (mxcsrControlBits_mxOr ..).trans (default' _)
  · simp only [ite_eq_right last,ite_eq_left (mt eqn.mp last),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨?_,by program_kept_but⟩
    constructor <;> first | rfl | assumption | exact (mxcsrControlBits_mxOr ..).trans (default' _)

end ProvableZdr.Llama2c.MapWeights.Embedding
