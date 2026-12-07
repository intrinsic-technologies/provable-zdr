import ProvableZdr.Llama2c.Compute.Forward.Head.Counter

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores.Slots (slot)

def output (v : Regs) (m : KernelData) (h : Nat) := BitVec.ofNat 64 (512*h)+memLoad m (Scores.model v m+144) 64
def query (v : Regs) (m : KernelData) (h : Nat) := memLoad m (Scores.model v m+208) 64+BitVec.ofNat 64 (512*h)
def footprint (v : Regs) (m : KernelData) (h pos : Nat) :=
  Scores.Slots.writes (word v 4) ++ (Softmax.Scan.writes (word v 4) (Scores.headRow v m h) pos ++
    WeightedSum.Clear.writes (word v 4) (output v m h))

/-- Permissions and separation for each of the layer's 32 slices, all in
    the original block 46 address space. Array contents may vary during execution. -/
structure Slice (cm : CodeMap) (v : Regs) (m : KernelData) (h pos : Nat) : Prop where
  query : Readable m (Layer.query v m h) 512
  keys : Readable m (Scores.firstKey v m h) (16384*pos+512)
  scores : Readable m (Scores.headRow v m h) (4*(pos+1))
  scoreWrite : Writable cm m (Scores.headRow v m h) (4*(pos+1))
  scoreStack : Apart m (Scores.headRow v m h) (4*(pos+1)) (word v 4) 168
  values : Readable m (Head.headValues v m h) (16384*pos+512)
  output : Readable m (Layer.output v m h) 512
  write : Writable cm m (Layer.output v m h) 512
  separateValues : NumDisjoint (Head.headValues v m h,16384*pos+512) (Layer.output v m h,512)
  separateStack : NumDisjoint (word v 4,168) (Layer.output v m h,512)
  separateRet : NumDisjoint (word v 4-8,8) (Layer.output v m h,512)
  model : ∀ x ∈ footprint v m h pos, Apart m (Scores.model v m) 264 x.1 x.2

structure Input (cm : CodeMap) (π πe : Placement) (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  initial : Head.Entry cm π πe v m 0 pos
  heads : memLoad m (Scores.model v m+12) 32=32
  stride : memLoad m (word v 4+120) 64=128
  slice : ∀ h<32, Slice cm v m h pos

def safe (off len : Nat) : Bool := Head.localSafe off len && decide (off+len≤72 ∨ 76≤off)

/-- Facts carried at the attention loop header after exactly h heads. -/
structure State (v u : Regs) (m n : KernelData) (h : Nat) : Prop where
  sp : word u 4=word v 4
  width : word u 3=128
  bytes : word u 9=512
  cursor : word u 14=BitVec.ofNat 64 (128*h)
  df : u[22]=v[22]
  controls : savedControls u=savedControls v
  number : memLoad n (word v 4+72) 32=BitVec.ofNat 32 h
  stack : ∀ off bits, Fits off (bits/8) 168 → safe off (bits/8)=true →
    memLoad n (slot (word v 4) off) bits=memLoad m (slot (word v 4) off) bits
  model : ∀ off bits, Fits off (bits/8) 264 →
    memLoad n (slot (Scores.model v m) off) bits=memLoad m (slot (Scores.model v m) off) bits
  frame : ∃ W, KeptBytes m n W

theorem initial {cm π πe v m pos} (p : Input cm π πe v m pos) : State v v m m 0 :=
  ⟨rfl,p.initial.setup.width,p.initial.bytes,p.initial.cursor,rfl,rfl,p.initial.setup.addr.number,fun _ _ _ _ => rfl,
    fun _ _ _ => rfl,[],KeptBytes.refl ..⟩

structure Pointers (v u : Regs) (m n : KernelData) (h : Nat) : Prop where
  model : Scores.model u n=Scores.model v m
  table : Scores.table u n=Scores.table v m
  score : Scores.headRow u n h=Scores.headRow v m h
  index : Scores.rowIndex u n h=Scores.rowIndex v m h
  key : Scores.firstKey u n h=Scores.firstKey v m h
  query : Scores.firstQuery u n=query v m h
  output : Head.headOutput u n=output v m h
  values : Head.headValues u n h=Head.headValues v m h
  writes : ∀ pos, Head.writes u n h pos=footprint v m h pos

theorem State.pointers {v u m n h} (s : State v u m n h) : Pointers v u m n h := by
  have model : Scores.model u n=Scores.model v m := by
    unfold Scores.model; rw [s.sp]; exact s.stack 56 64 ⟨by decide,by decide⟩ (by decide)
  have table : Scores.table u n=Scores.table v m := by
    unfold Scores.table; rw [model]; exact s.model 232 64 ⟨by decide,by decide⟩
  have row : Scores.headRow u n h=Scores.headRow v m h := by unfold Scores.headRow; rw [table]
  have index : Scores.rowIndex u n h=Scores.rowIndex v m h := by
    unfold Scores.rowIndex; rw [s.sp]; exact congrArg _ (s.stack 128 64 ⟨by decide,by decide⟩ (by decide))
  have offset : word u 14 <<< 2=BitVec.ofNat 64 (512*h) := by
    rw [s.cursor,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul]
    congr 1; omega
  have out : Head.headOutput u n=output v m h := by
    unfold Head.headOutput output; rw [model,offset]; exact congrArg _ (s.model 144 64 ⟨by decide,by decide⟩)
  refine ⟨model,table,row,index,?_,?_,out,?_,?_⟩
  · unfold Scores.firstKey; rw [model,index]
    exact congrArg (·+(Scores.rowIndex v m h <<< 2)) (s.model 248 64 ⟨by decide,by decide⟩)
  · unfold Scores.firstQuery query; rw [model,offset]
    exact congrArg (·+BitVec.ofNat 64 (512*h)) (s.model 208 64 ⟨by decide,by decide⟩)
  · unfold Head.headValues; rw [model,index]
    exact congrArg (·+(Scores.rowIndex v m h <<< 2)) (s.model 256 64 ⟨by decide,by decide⟩)
  · intro pos; simp only [Head.writes,footprint,s.sp,row,out]

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
