import ProvableZdr.Llama2c.Compute.Forward.Heads.Locals

namespace ProvableZdr.Llama2c.Compute.Forward.Heads
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open AttentionNorm
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

structure Data (v : Regs) (m : KernelData) (layer pos : Nat) (file q s : BitVec 64) : Prop where
  buffers : Buffers img.code m (layout (queryArgs v m) m layer) pos
  saved : Saved v m pos
  keepSaved : ∀ i bits, (i,bits)∈permanent → Outside (word v 4+BitVec.ofNat 64 i,bits/8) (toHeadWrites v m layer pos file q s)
  keepFields : ∀ i bits, (i,bits)∈fieldOffsets → Outside (word v 4+BitVec.ofNat 64 i,bits/8)
    (QKV.toHeadsWrites (queryArgs v m) m layer pos file q s)
  stride : word v 5=4096
  coeff : Readable m (π.pc code 548+7+(π.rel32 code 14).signExtend 64) 8
  exp : Softmax.Exp.Space img.code π Img.place_expf m (word v 4)
  bottom : 12≤(word v 4).toNat

/-- Reconstruct head zero's inputs and all 32 slices from pre-reduction
    memory, the normalized caller saves and the two installed cache rows. -/
theorem fromCache {start budget v w m n layer pos file q s} (h : QKV.HeadInputs (queryArgs v m) w m n layer pos)
    (rows : RowsFrom start budget v w m n layer pos file q s) (u : QuantInput v m pos q s)
    (hl : HeadLayout v m layer pos file q s) (d : Data v m layer pos file q s)
    (f : KeptBytes m n (toHeadWrites v m layer pos file q s)) (ctrl : Rope.Powf.DefaultControl v) :
    Layer.Input img.code π Img.place_expf w n pos ∧ Layer.Outer w n pos ∧ Fields (word v 4) v pos n := by
  let b := layout (queryArgs v m) m layer
  let cv := QKV.cacheArgs (queryArgs v m) m
  have sp0 : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have sp := h.sp.trans sp0
  have cs : word cv 4=word v 4 := (QKV.cacheSP ..).trans sp0
  have wcs : word w 4=word cv 4 := sp.trans cs.symm
  have inj := hl.cache.buffers.origin.injective
  have saved := d.saved.after sp u.stack.read inj f d.keepSaved
  have fields := keptFields rows u inj d.keepFields
  have loc := located h
  have slice := fun i hi => d.buffers.slice f loc i hi
  have model : Scores.model w n=Cache.model cv m := h.model.trans (QKV.cacheModel ..).symm
  have mread := hl.cache.buffers.origin.model
  have stack := hl.cache.buffers.stack
  have stack168 : Musl.Fmt.Region n (word w 4) 168 := by
    rw [wcs]; simpa using (stack.ofSpace f.space).sub 0 168 (by decide) (by decide)
  have md : Readable n (Scores.model w n) 264 := model.symm ▸ f.readable mread
  have sep : Apart n (Scores.model w n) 264 (word w 4) 168 := by
    rw [model,wcs]
    exact Apart.of_space' f.space (hl.cache.buffers.origin.apart.sub hl.cache.buffers.origin.stack.1 (Nat.le_refl _) (by dsimp only [cv]; omega))
  have fld (i bits : Nat) (fit : Fits i (bits/8) 264) :
      memLoad n (Scores.model w n+BitVec.ofNat 64 i) bits=memLoad m (Cache.model cv m+BitVec.ofNat 64 i) bits := by
    rw [QKV.cacheModel]; exact h.fields i bits fit
  have control : Rope.Powf.DefaultControl w := (congrArg Prod.snd h.controls).trans (by simpa [Rope.Powf.DefaultControl,queryArgs] using ctrl)
  have cnt : memLoad n (word w 4+144) 64=BitVec.ofNat 64 (pos+1) := by rw [sp,fields.count,u.position,BitVec.ofNat_add]; rfl
  have mdlField {i : Nat} (fit : Fits i 8 264) : Apart n (Scores.model w n+BitVec.ofNat 64 i) 8 (word w 4) 168 := by
    have hi := fit.ending
    have addr := toNat_add_ofNat md.1 (by omega : i<264)
    exact (sep.symm.sub md.1 (by omega) (by omega)).symm
  let z := slice 0 (by decide)
  have qzero : Scores.firstQuery w n=Layer.query w n 0 := by unfold Scores.firstQuery Layer.query; rw [h.cursor]; rfl
  have ozero : Head.headOutput w n=Layer.output w n 0 := by unfold Head.headOutput Layer.output; rw [h.cursor]; rfl
  have setup : Scores.Setup img.code w n 0 pos := by
    refine ⟨⟨⟨stack168.read,stack168.write,inj.of_space f.space⟩,?_,h.position,u.release,h.sp.symm ▸ h.count,by decide,?_⟩,
      h.width,control,saved.share,saved.limit,cnt,?_,mdlField ⟨by decide,by decide⟩⟩
    · simpa using (⟨by decide,by decide⟩ : Fits 0 240 264).read md
    · exact (fld 24 32 ⟨by decide,by decide⟩).trans hl.cache.buffers.origin.seqLen
    · exact (⟨by decide,by decide⟩ : Fits 248 8 264).read md
  have bs : Scores.Buffers img.code w n 0 pos := ⟨h.sp.symm ▸ h.group,by rw [sp,fields.stride,d.stride],
    qzero.symm ▸ z.query,z.keys,z.scores,z.scoreWrite,z.scoreStack⟩
  have away (off : Nat) (fit : Fits off 8 264) (x) (hx : x∈Layer.footprint w n 0 pos) :
      Apart n (Scores.model w n+BitVec.ofNat 64 off) 8 x.1 x.2 := by
    have hi := fit.ending
    have addr := toNat_add_ofNat md.1 (by omega : off<264)
    exact ((z.model x hx).symm.sub md.1 (by omega) (by omega)).symm
  have direction : w[22].get 1=0 := by
    rw [h.df]; simpa [cv,QKV.cacheArgs] using hl.cache.buffers.df
  have entry : Head.Entry img.code π Img.place_expf w n 0 pos := by
    refine ⟨setup,bs,h.cursor,direction,h.bytes,saved.bytes,saved.count,sp.symm ▸ fields.packedBytes,saved.last,f.readable d.coeff,
      sp.symm ▸ d.exp.kept f,sp.symm ▸ d.bottom,by decide +kernel,md,sep,⟨?_,?_⟩,?_,z.values,ozero.symm ▸ z.output,
      ozero.symm ▸ z.write,ozero.symm ▸ z.separateValues,ozero.symm ▸ z.separateStack,ozero.symm ▸ z.separateRet⟩
    · exact fun x hx => away 144 ⟨by decide,by decide⟩ x (List.mem_append_right _ (List.mem_append_left _ hx))
    · exact fun x hx => away 256 ⟨by decide,by decide⟩ x (List.mem_append_right _ (List.mem_append_left _ hx))
    · rw [ozero]; exact fun x hx => away 256 ⟨by decide,by decide⟩ x (List.mem_append_right _ (List.mem_append_right _ hx))
  refine ⟨⟨entry,(fld 12 32 ⟨by decide,by decide⟩).trans hl.cache.settings.heads,saved.width,slice⟩,
    ⟨wcs.symm ▸ f.readable stack.read,?_,h.sp.symm ▸ h.dim⟩,fields⟩
  intro i hi; rw [loc.sp,loc.score,loc.output]; exact ⟨d.buffers.apartScores i hi,d.buffers.apartStack i hi⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads
