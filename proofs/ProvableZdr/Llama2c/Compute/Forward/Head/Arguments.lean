import ProvableZdr.Llama2c.Compute.Forward.Head.Entry

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (headRow)
open WeightedSum (BeforeClear)

variable {cm : CodeMap} {π πe : Placement} {v w : Regs} {m n : KernelData} {h pos : Nat}
variable (p : Entry cm π πe v m h pos) (r : Scores.Prepared v w m n h pos)
  (slots : Scores.Slots.Values n (word v 4) (Scores.table v m) (Scores.headIndex h) (word v 14 <<< 2) (headRow v m h))
  (f : KeptBytes m n (Scores.Slots.writes (word v 4)))

include p r slots f in
theorem Entry.division : Softmax.Division.Input cm π n (word w 4) (word w 10) pos := by
  rw [r.sp,r.score]
  have field (off bits : Nat) (fit : Fits off (bits/8) 168) (away : Scores.Slots.untouched off (bits/8)=true) :=
    Scores.Slots.unchanged p.setup.addr.stack f fit away
  refine ⟨p.setup.addr.posLt,f.readable p.setup.addr.stack.read,?_,?_,slots.row,?_,?_,f.readable p.buffers.read,
    f.writable p.buffers.write,Apart.of_space' f.space p.buffers.apart,f.readable p.coeff⟩
  · exact (field 76 32 ⟨by decide,by decide⟩ (by decide)).trans p.setup.addr.position
  · exact (field 88 32 ⟨by decide,by decide⟩ (by decide)).trans p.count
  · rw [slots.table,slots.index]; rfl
  · exact (field 160 64 ⟨by decide,by decide⟩ (by decide)).trans p.packed

include p r f in
theorem Entry.valueInputs (ptr : SetupPointers v w m n h) : BeforeClear cm π w n pos := by
  let st := p.setup.addr.stack
  have field (off bits : Nat) (fit : Fits off (bits/8) 168) (away : Scores.Slots.untouched off (bits/8)=true) :=
    Scores.Slots.unchanged st f fit away
  have low := st.read.1
  have sp8 : (word v 4+8).toNat=(word v 4).toNat+8 := toNat_add_ofNat low (by decide : 8<168)
  have outField := p.modelField 144 (⟨by decide,by decide⟩ : Fits 144 8 264)
  have descApart : Apart m (Scores.model v m+144) 8 (word v 4+8) 8 := outField.sub low (by omega) (by omega)
  have space : WeightedSum.Clear.Space cm π n (word w 4) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,p.pc,?_,?_,st.injective.of_space f.space⟩
    · rw [r.sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 64 168).read st.read)
    · rw [r.sp]; exact f.writable ((⟨by decide,by decide⟩ : Fits 8 8 168).write st.write)
    · rw [r.sp]; exact f.writable ((⟨by decide,by decide⟩ : Fits 24 8 168).write st.write)
    · rw [ptr.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 144 8 264).read p.model)
    · rw [ptr.model,r.sp]; exact Apart.of_space' f.space descApart
    · rw [r.sp]; exact f.writable p.exp.push
    · rw [r.sp]; exact f.readable p.exp.retRead
    · rw [ptr.output]; exact f.writable p.write
    · rw [ptr.output,r.sp]; exact p.separateRet
  refine ⟨space,p.setup.addr.posLt,MxcsrMasked.of_saved r.controls (Rope.maskedControl p.setup.controls),
    r.df.symm ▸ p.df,r.width,(congrArg (Value.get 64) r.bytes).trans p.bytes,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r.bp,r.stop]
  · rw [r.sp]; exact (field 44 32 ⟨by decide,by decide⟩ (by decide)).trans p.buffers.groups
  · rw [r.sp]; exact (field 40 32 ⟨by decide,by decide⟩ (by decide)).trans p.setup.limit
  · rw [r.sp]; exact (field 16 64 ⟨by decide,by decide⟩ (by decide)).trans p.buffers.stride
  · rw [r.sp]; exact (field 48 64 ⟨by decide,by decide⟩ (by decide)).trans p.byteStride
  · rw [ptr.model]; exact f.readable ((⟨by decide,by decide⟩ : Fits 256 8 264).read p.model)
  · rw [ptr.model,ptr.output,r.sp]; exact fun x hx => Apart.of_space' f.space (p.modelClear x hx)
  · rw [ptr.source]; exact f.readable p.values
  · rw [r.bp]; exact f.readable p.buffers.read
  · rw [ptr.output]; exact f.readable p.output
  · rw [ptr.output,ptr.source]; exact p.separateValues
  · rw [ptr.output,r.sp]; have apart := p.separateStack
    unfold NumDisjoint at apart ⊢; dsimp only at apart ⊢; omega
  · rw [r.sp]; have := p.bottom; omega

end ProvableZdr.Llama2c.Compute.Forward.Head
