import ProvableZdr.Llama2c.Compute.Forward.Heads.Layer

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000

private theorem keptField {cm π πe v m pos h} (p : Input cm π πe v m pos) (hr : h<32)
    {off len : Nat} (fit : Fits off len 264) {x} (hx : x ∈ footprint v m h pos) :
    Apart m (Scores.model v m+BitVec.ofNat 64 off) len x.1 x.2 := by
  have bound := fit.ending
  have nonzero := fit.positive
  have addr := toNat_add_ofNat p.initial.model.1 (by omega : off<264)
  exact (((p.slice h hr).model x hx).symm.sub p.initial.model.1 (by omega) (by omega)).symm

/-- Reconstruct all of the next head's preconditions from the original layer
    geometry and the stack and transformer fields preserved by earlier heads. -/
theorem entry {cm π πe v u m n h pos} (p : Input cm π πe v m pos) (s : State v u m n h) (hr : h<32) :
    Head.Entry cm π πe u n h pos ∧ Head.Counter u n h pos := by
  obtain ⟨W,f⟩ := s.frame
  let ref := p.initial
  let a := p.slice h hr
  have r := s.pointers
  have st : Scores.Slots.Stack cm n (word u 4) := by
    rw [s.sp]; exact ⟨f.readable ref.setup.addr.stack.read,f.writable ref.setup.addr.stack.write,
      ref.setup.addr.stack.injective.of_space f.space⟩
  have desc : Readable n (Scores.model u n) 264 := by rw [r.model]; exact f.readable ref.model
  have setup : Scores.Setup cm u n h pos := by
    refine ⟨⟨st,?_,?_,ref.setup.addr.posLt,?_,hr,?_⟩,s.width,(congrArg Prod.snd s.controls).trans ref.setup.controls,
      ?_,?_,?_,?_,?_⟩
    · rw [r.model]; exact f.readable ref.setup.addr.descriptor
    · rw [s.sp]; exact (s.stack 76 32 ⟨by decide,by decide⟩ (by decide)).trans ref.setup.addr.position
    · rw [s.sp]; exact s.number
    · rw [r.model]; exact (s.model 24 32 ⟨by decide,by decide⟩).trans ref.setup.addr.seqLen
    · rw [s.sp]; exact (s.stack 140 32 ⟨by decide,by decide⟩ (by decide)).trans ref.setup.share
    · rw [s.sp]; exact (s.stack 40 32 ⟨by decide,by decide⟩ (by decide)).trans ref.setup.limit
    · rw [s.sp]; exact (s.stack 144 64 ⟨by decide,by decide⟩ (by decide)).trans ref.setup.count
    · rw [r.model]; exact f.readable ref.setup.keyField
    · rw [r.model,s.sp]; exact Apart.of_space' f.space ref.setup.apart
  have buffers : Scores.Buffers cm u n h pos := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [s.sp]; exact (s.stack 44 32 ⟨by decide,by decide⟩ (by decide)).trans ref.buffers.groups
    · rw [s.sp]; exact (s.stack 16 64 ⟨by decide,by decide⟩ (by decide)).trans ref.buffers.stride
    · rw [r.query]; exact f.readable a.query
    · rw [r.key]; exact f.readable a.keys
    · rw [r.score]; exact f.readable a.scores
    · rw [r.score]; exact f.writable a.scoreWrite
    · rw [r.score,s.sp]; exact Apart.of_space' f.space a.scoreStack
  have model := r.model
  change WeightedSum.Clear.transformer n (word u 4)=Scores.model v m at model
  have soft (x) (hx : x ∈ Softmax.Scan.writes (word v 4) (Scores.headRow v m h) pos) : x ∈ footprint v m h pos :=
    List.mem_append_right _ (List.mem_append_left _ hx)
  have clear (x) (hx : x ∈ WeightedSum.Clear.writes (word v 4) (output v m h)) : x ∈ footprint v m h pos :=
    List.mem_append_right _ (List.mem_append_right _ hx)
  constructor
  · refine ⟨setup,buffers,s.cursor,s.df.symm ▸ ref.df,s.bytes,?_,?_,?_,?_,f.readable ref.coeff,?_,?_,ref.pc,
      desc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [s.sp]; exact (s.stack 48 64 ⟨by decide,by decide⟩ (by decide)).trans ref.byteStride
    · rw [s.sp]; exact (s.stack 88 32 ⟨by decide,by decide⟩ (by decide)).trans ref.count
    · rw [s.sp]; exact (s.stack 160 64 ⟨by decide,by decide⟩ (by decide)).trans ref.packed
    · rw [s.sp]; exact (s.stack 152 64 ⟨by decide,by decide⟩ (by decide)).trans ref.last
    · rw [s.sp]; exact ref.exp.kept f
    · rw [s.sp]; exact ref.bottom
    · rw [r.model,s.sp]; exact Apart.of_space' f.space ref.modelStack
    · constructor
      · rw [model,r.score,s.sp]
        exact fun x hx => Apart.of_space' f.space (keptField p hr (⟨by decide,by decide⟩ : Fits 144 8 264) (soft x hx))
      · rw [model,r.score,s.sp]
        exact fun x hx => Apart.of_space' f.space (keptField p hr (⟨by decide,by decide⟩ : Fits 256 8 264) (soft x hx))
    · rw [r.model,r.output,s.sp]
      exact fun x hx => Apart.of_space' f.space (keptField p hr (⟨by decide,by decide⟩ : Fits 256 8 264) (clear x hx))
    · rw [r.values]; exact f.readable a.values
    · rw [r.output]; exact f.readable a.output
    · rw [r.output]; exact f.writable a.write
    · rw [r.values,r.output]; exact a.separateValues
    · rw [r.output,s.sp]; exact a.separateStack
    · rw [r.output,s.sp]; exact a.separateRet
  · refine ⟨?_,?_,?_⟩
    · rw [r.model]; exact (s.model 12 32 ⟨by decide,by decide⟩).trans p.heads
    · rw [s.sp]; exact (s.stack 120 64 ⟨by decide,by decide⟩ (by decide)).trans p.stride
    · rw [r.model,r.writes]; exact fun x hx => Apart.of_space' f.space
        (keptField p hr (⟨by decide,by decide⟩ : Fits 12 4 264) hx)

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
