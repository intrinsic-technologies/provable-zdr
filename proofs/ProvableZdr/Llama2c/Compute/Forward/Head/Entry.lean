import ProvableZdr.Llama2c.Compute.Forward.Head.Scores
import ProvableZdr.Llama2c.Compute.Forward.Scores.Input

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (headRow)
open WeightedSum (BeforeClear)
open WeightedSum.Clear (transformer)
set_option maxRecDepth 18000

def headOutput (v : Regs) (m : KernelData) := (word v 14 <<< 2)+memLoad m (Scores.model v m+144) 64
def headValues (v : Regs) (m : KernelData) (h : Nat) := memLoad m (Scores.model v m+256) 64+(Scores.rowIndex v m h <<< 2)

/-- Memory and live inputs at block 46, before it initializes any of the
    per-head stack fields. The model fields are offsets in the transformer. -/
structure Entry (cm : CodeMap) (π πe : Placement) (v : Regs) (m : KernelData) (h pos : Nat) : Prop where
  setup : Scores.Setup cm v m h pos
  buffers : Scores.Buffers cm v m h pos
  cursor : word v 14=BitVec.ofNat 64 (128*h)
  df : v[22].get 1=0
  bytes : word v 9=512
  byteStride : memLoad m (word v 4+48) 64=16384
  count : memLoad m (word v 4+88) 32=BitVec.ofNat 32 (pos+1)
  packed : memLoad m (word v 4+160) 64=BitVec.ofNat 64 (16*((pos+1)/4))
  last : memLoad m (word v 4+152) 64=BitVec.ofNat 64 (4*pos)
  coeff : Readable m (π.pc code 548+7+(π.rel32 code 14).signExtend 64) 8
  exp : Softmax.Exp.Space cm π πe m (word v 4)
  bottom : 12≤(word v 4).toNat
  pc : (π.pc code 574).toNat<Memory.userLimit
  model : Readable m (Scores.model v m) 264
  modelStack : Apart m (Scores.model v m) 264 (word v 4) 168
  soft : Descriptor m (word v 4) (headRow v m h) pos
  modelClear : ∀ r ∈ WeightedSum.Clear.writes (word v 4) (headOutput v m),
    Apart m (Scores.model v m+256) 8 r.1 r.2
  values : Readable m (headValues v m h) (16384*pos+512)
  output : Readable m (headOutput v m) 512
  write : Writable cm m (headOutput v m) 512
  separateValues : NumDisjoint (headValues v m h,16384*pos+512) (headOutput v m,512)
  separateStack : NumDisjoint (word v 4,168) (headOutput v m,512)
  separateRet : NumDisjoint (word v 4-8,8) (headOutput v m,512)

/-- R14 selects the same 512-byte head in the query and output vectors
    as the integer head number used for the score and cache slices. -/
theorem Entry.offset {cm π πe v m h pos} (p : Entry cm π πe v m h pos) :
    word v 14 <<< 2=BitVec.ofNat 64 (512*h) := by
  rw [p.cursor,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul]
  congr 1; omega

structure SetupPointers (v w : Regs) (m n : KernelData) (h : Nat) : Prop where
  model : transformer n (word w 4)=Scores.model v m
  base : WeightedSum.Clear.headBase n (word w 4)=memLoad m (Scores.model v m+144) 64
  output : WeightedSum.Clear.output n (word w 4)=headOutput v m
  cache : WeightedSum.valuesBase w n=memLoad m (Scores.model v m+256) 64
  source : WeightedSum.source w n=headValues v m h

theorem Entry.modelField {cm π πe v m h pos} (p : Entry cm π πe v m h pos) (off : Nat) (fit : Fits off 8 264) :
    Apart m (Scores.model v m+BitVec.ofNat 64 off) 8 (word v 4) 168 := by
  have room := fit.ending
  have addr := toNat_add_ofNat p.model.1 (by omega : off<264)
  exact (p.modelStack.symm.sub p.model.1 (by omega) (by omega)).symm

theorem Entry.pointers {cm π πe v w m n h pos} (p : Entry cm π πe v m h pos) (r : Scores.Prepared v w m n h pos)
    (slots : Scores.Slots.Values n (word v 4) (Scores.table v m) (Scores.headIndex h) (word v 14 <<< 2) (headRow v m h))
    (f : KeptBytes m n (Scores.Slots.writes (word v 4))) : SetupPointers v w m n h := by
  have model : transformer n (word w 4)=Scores.model v m := by
    unfold transformer; rw [r.sp]; exact Scores.Slots.unchanged p.setup.addr.stack f
      (⟨by decide,by decide⟩ : Fits 56 (64/8) 168) (by decide)
  have field (off : Nat) (fit : Fits off 8 264) :=
    Scores.Slots.external p.setup.addr.stack f (bits:=64) (fit.read p.model) (p.modelField off fit)
  have base : WeightedSum.Clear.headBase n (word w 4)=memLoad m (Scores.model v m+144) 64 := by
    unfold WeightedSum.Clear.headBase; rw [model]; exact field 144 ⟨by decide,by decide⟩
  have cache : WeightedSum.valuesBase w n=memLoad m (Scores.model v m+256) 64 := by
    unfold WeightedSum.valuesBase; rw [model]; exact field 256 ⟨by decide,by decide⟩
  exact ⟨model,base,by unfold WeightedSum.Clear.output; rw [base,r.sp,slots.query]; rfl,cache,
    by unfold WeightedSum.source; rw [cache,r.index]; rfl⟩

end ProvableZdr.Llama2c.Compute.Forward.Head
