import ProvableZdr.Llama2c.Compute.Forward.Softmax.Head
import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Phase

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open WeightedSum (BeforeClear)
open WeightedSum.Clear (transformer headBase output)

/-- The two transformer fields needed by the value phase lie outside the
    score prefix and softmax scratch. They are read through the stack's model pointer. -/
structure Descriptor (m : KernelData) (sp score : BitVec 64) (pos : Nat) : Prop where
  output : ∀ r ∈ Softmax.Scan.writes sp score pos, Apart m (transformer m sp+144) 8 r.1 r.2
  values : ∀ r ∈ Softmax.Scan.writes sp score pos, Apart m (transformer m sp+256) 8 r.1 r.2

structure Pointers (m n : KernelData) (sp : BitVec 64) : Prop where
  model : transformer n sp=transformer m sp
  base : headBase n sp=headBase m sp
  output : WeightedSum.Clear.output n sp=WeightedSum.Clear.output m sp
  cache : memLoad n (transformer n sp+256) 64=memLoad m (transformer m sp+256) 64

theorem pointers {cm π v m n score pos} (p : BeforeClear cm π v m pos) (division : Softmax.Division.Input cm π m (word v 4) score pos)
    (desc : Descriptor m (word v 4) score pos) (bottom : 12≤(word v 4).toNat)
    (f : KeptBytes m n (Softmax.Scan.writes (word v 4) score pos)) : Pointers m n (word v 4) := by
  let sp := word v 4
  have slot (off bits : Nat) (fit : Fits off (bits/8) 168) (scratch : 28≤off) (where_ : off+bits/8≤80) :=
    Softmax.Scan.field division p.space.injective bottom f fit (Or.inr (Or.inr scratch)) (Or.inl where_)
  have modelEq : transformer n sp=transformer m sp := slot 56 64 ⟨by decide,by decide⟩ (by decide) (by decide)
  have head : headBase n sp=headBase m sp := by
    unfold headBase; rw [modelEq]; exact f.load p.space.desc.1 desc.output
  have offset : memLoad n (sp+32) 64=memLoad m (sp+32) 64 := slot 32 64 ⟨by decide,by decide⟩ (by decide) (by decide)
  exact ⟨modelEq,head,by unfold output; rw [offset,head],by rw [modelEq]; exact f.load p.model.1 desc.values⟩

/-- Recover the complete memset and value-row inputs after normalization
    using only data and separation from the original block 64. -/
theorem beforeClear {cm π v a m n score pos} (p : BeforeClear cm π v m pos)
    (division : Softmax.Division.Input cm π m (word v 4) score pos) (bottom : 12≤(word v 4).toNat)
    (f : KeptBytes m n (Softmax.Scan.writes (word v 4) score pos)) (ptr : Pointers m n (word v 4))
    (sp : word a 4=word v 4) (width : word a 3=128) (bytes : word a 9=word v 9)
    (bp : word a 5=word v 5) (r12 : word a 12=word v 12) (r13 : word a 13=word v 13)
    (df : a[22]=v[22]) (controls : savedControls a=savedControls v) :
    BeforeClear cm π a n pos := by
  have space : WeightedSum.Clear.Space cm π n (word v 4) := by
    refine ⟨f.readable p.space.stack,f.writable p.space.scratch8,f.writable p.space.scratch24,?_,?_,
      f.writable p.space.push,f.readable p.space.retRead,p.space.pc,?_,?_,p.space.injective.of_space f.space⟩
    · rw [ptr.model]; exact f.readable p.space.desc
    · rw [ptr.model]; exact Apart.of_space' f.space p.space.separateDesc
    · rw [ptr.output]; exact f.writable p.space.writable
    · rw [ptr.output]; exact p.space.separateOut
  have val : WeightedSum.valuesBase a n=WeightedSum.valuesBase v m := by unfold WeightedSum.valuesBase; rw [sp,ptr.cache]
  have src : WeightedSum.source a n=WeightedSum.source v m := by unfold WeightedSum.source; rw [val,r12]
  have slot (off bits : Nat) (fit : Fits off (bits/8) 168) (safe : off+bits/8≤8 ∨ 12≤off ∧ off+bits/8≤24 ∨ 28≤off)
      (ends : off+bits/8≤80) := Softmax.Scan.field division p.space.injective bottom f fit safe (Or.inl ends)
  refine ⟨sp.symm ▸ space,p.position,MxcsrMasked.of_saved controls p.mx,df.symm ▸ p.df,width,bytes.trans p.bytes,?_,?_,?_,?_,?_,
    ?_,?_,src.symm ▸ f.readable p.values,bp.symm ▸ f.readable p.scores,?_,?_,?_,sp.symm ▸ p.bottom⟩
  · rw [r13,bp,p.stop]
  · rw [sp]; exact (slot 44 32 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.groups
  · rw [sp]; exact (slot 40 32 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.bound
  · rw [sp]; exact (slot 16 64 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.indexStride
  · rw [sp]; exact (slot 48 64 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.byteStride
  · rw [sp,ptr.model]; exact f.readable p.model
  · rw [sp,ptr.model,ptr.output]
    intro r hr; exact Apart.of_space' f.space (p.modelApart r hr)
  · rw [sp,ptr.output]; exact f.readable p.output
  · rw [src,sp,ptr.output]; exact p.separateValues
  · rw [sp,ptr.output]; exact p.separateStack

end ProvableZdr.Llama2c.Compute.Forward.Head
