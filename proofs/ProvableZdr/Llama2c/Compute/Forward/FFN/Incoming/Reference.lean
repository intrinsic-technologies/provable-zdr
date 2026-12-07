import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.View

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open AttentionNorm
open Projection (Outside)
set_option maxRecDepth 18000

/-- Explicit values written before head zero for the metadata that the FFN
    reads. The reference store is computable from the incoming layer state. -/
def slots (v : Regs) (layer : Nat) : List Slot :=
  [⟨128,64,Cache.index layer⟩,⟨192,32,(word v 9).setWidth 32⟩,⟨208,64,QKV.delta layer⟩,
   ⟨264,64,word v 14⟩,⟨200,64,word v 10⟩,⟨184,64,word v 8⟩]

def reference (v : Regs) (m : KernelData) (layer : Nat) := Slot.record (word v 4) m (slots v layer)
def slotWrites (v : Regs) (layer : Nat) := (slots v layer).map (Slot.range (word v 4))
def stable : List (Nat × Nat) := [(224,64),(272,32),(248,64),(92,32),(176,64),(216,64)]

theorem slotsFit (v : Regs) (layer : Nat) : ∀ s∈slots v layer, Fits s.off (s.bits/8) 280 := by
  intro s hs; simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide

private theorem reverseFrame {m n W} (f : KeptBytes m n W) : KeptBytes n m W := by
  obtain ⟨backing,h⟩ := f.eq
  refine ⟨⟨m.backing,by rw [h]⟩,?_,f.nextPage.symm,?_⟩
  · intro a lo away
    exact (f.bytes a lo (fun x hx => Apart.of_space' f.space.symm (away x hx))).symm
  · intro p o ho away
    exact (f.cells p o ho (by simpa only [f.space] using away)).symm

theorem referenceFrame {v m n layer W} (f : KeptBytes m n W) :
    KeptBytes (reference v m layer) n (slotWrites v layer ++ W) :=
  (reverseFrame (Slot.frame (word v 4) m (slots v layer))).trans f

local macro "slot_ok" : tactic => `(tactic| simp [slots,Slot.Valid])

structure Refers (v : Regs) (m ref : KernelData) (layer : Nat) : Prop where
  model : memLoad ref (word v 4+56) 64=memLoad m (word v 4+56) 64
  ptr : memLoad ref (word v 4+112) 64=memLoad m (word v 4+112) 64
  cache : memLoad ref (word v 4+128) 64=Cache.index layer
  bound : memLoad ref (word v 4+192) 32=(word v 9).setWidth 32
  offset : memLoad ref (word v 4+208) 64=QKV.delta layer
  residual : memLoad ref (word v 4+264) 64=word v 14
  displacement : memLoad ref (word v 4+200) 64=word v 10
  hiddenPtr : memLoad ref (word v 4+224) 64=memLoad m (word v 4+224) 64
  hidden : memLoad ref (word v 4+272) 32=memLoad m (word v 4+272) 32
  hiddenBytes : memLoad ref (word v 4+248) 64=memLoad m (word v 4+248) 64
  dim : memLoad ref (word v 4+92) 32=memLoad m (word v 4+92) 32
  num : memLoad ref (word v 4+176) 64=memLoad m (word v 4+176) 64
  index : memLoad ref (word v 4+184) 64=word v 8
  stride : memLoad ref (word v 4+216) 64=memLoad m (word v 4+216) 64
  fields : ∀ i bits, Fits i (bits/8) 264 → memLoad ref (Scores.model v m+BitVec.ofNat 64 i) bits=memLoad m (Scores.model v m+BitVec.ofNat 64 i) bits

private theorem readSlot {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) (off bits : Nat) (fit : Fits off (bits/8) 280)
    (ok : (slots v layer).all (fun t => decide (Slot.Valid 280 off bits t))=true) :
    memLoad (reference v m layer) (word v 4+BitVec.ofNat 64 off) bits =
      (slots v layer).foldl (Slot.updated off bits) (memLoad m (word v 4+BitVec.ofNat 64 off) bits) :=
  Slot.load stack fit _ (fun t ht => of_decide_eq_true ((List.all_eq_true.mp ok) t ht))

private theorem read_model {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+56) 64=memLoad m (word v 4+56) 64 := by
  have h := readSlot (layer:=layer) stack 56 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_ptr {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+112) 64=memLoad m (word v 4+112) 64 := by
  have h := readSlot (layer:=layer) stack 112 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_cache {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+128) 64=Cache.index layer := by
  have h := readSlot (layer:=layer) stack 128 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_bound {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+192) 32=(word v 9).setWidth 32 := by
  have h := readSlot (layer:=layer) stack 192 32 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_offset {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+208) 64=QKV.delta layer := by
  have h := readSlot (layer:=layer) stack 208 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_residual {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+264) 64=word v 14 := by
  have h := readSlot (layer:=layer) stack 264 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_displacement {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+200) 64=word v 10 := by
  have h := readSlot (layer:=layer) stack 200 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_hiddenPtr {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+224) 64=memLoad m (word v 4+224) 64 := by
  have h := readSlot (layer:=layer) stack 224 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_hidden {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+272) 32=memLoad m (word v 4+272) 32 := by
  have h := readSlot (layer:=layer) stack 272 32 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_hiddenBytes {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+248) 64=memLoad m (word v 4+248) 64 := by
  have h := readSlot (layer:=layer) stack 248 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_dim {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+92) 32=memLoad m (word v 4+92) 32 := by
  have h := readSlot (layer:=layer) stack 92 32 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_num {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+176) 64=memLoad m (word v 4+176) 64 := by
  have h := readSlot (layer:=layer) stack 176 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_index {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+184) 64=word v 8 := by
  have h := readSlot (layer:=layer) stack 184 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

private theorem read_stride {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) :
    memLoad (reference v m layer) (word v 4+216) 64=memLoad m (word v 4+216) 64 := by
  have h := readSlot (layer:=layer) stack 216 64 ⟨by decide,by decide⟩ (by slot_ok)
  simpa [slots,Slot.updated] using h

theorem refers {v m layer} (stack : Musl.Fmt.Region m (word v 4) 280) (rdModel : Readable m (Scores.model v m) 264)
    (sep : Apart m (Scores.model v m) 264 (word v 4) 280) : Refers v m (reference v m layer) layer := by
  refine ⟨read_model stack,read_ptr stack,read_cache stack,read_bound stack,read_offset stack,read_residual stack,read_displacement stack,read_hiddenPtr stack,read_hidden stack,read_hiddenBytes stack,read_dim stack,read_num stack,read_index stack,read_stride stack,?_⟩
  intro i bits fit
  have hi := fit.ending
  have pos := fit.positive
  have addr := toNat_add_ofNat rdModel.1 (by omega : i<264)
  exact Slot.outside stack (fit.read rdModel) ((sep.symm.sub rdModel.1 (by omega) (by omega)).symm) (slots v layer) (slotsFit v layer)

private theorem agree {v a m ref n pos layer file q s W} (h : QKV.HeadInputs (queryArgs v m) a m n layer pos)
    (fields : AttentionNorm.Fields (word v 4) v pos n) (f : KeptBytes m n W)
    (hl : HeadLayout v m layer pos file q s) (away : ∀ i bits, (i,bits)∈stable → Outside (word v 4+BitVec.ofNat 64 i,bits/8) W)
    (refers : Refers v m ref layer) : View v a ref n := by
  let cv := QKV.cacheArgs (queryArgs v m) m
  have sp0 : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have sp := h.sp.trans sp0
  have oldModel : QKV.model (queryArgs v m) m=Scores.model v m := by unfold QKV.model Scores.model; rw [sp0]
  have mod0 : Cache.model cv m=Scores.model v m := (QKV.cacheModel ..).trans oldModel
  have cs : word cv 4=word v 4 := (QKV.cacheSP ..).trans sp0
  have stack : Musl.Fmt.Region m (word v 4) 280 := cs ▸ hl.cache.buffers.stack
  have model : Scores.model v ref=Scores.model v m := refers.model
  refine ⟨sp,(h.model.trans oldModel).trans model.symm,?_,?_⟩
  · intro i bits fit; rw [model]
    exact (h.fields i bits fit).trans (by rw [oldModel]; exact (refers.fields i bits fit).symm)
  · intro i bits mem
    have keep (j b : Nat) (yes : (j,b)∈stable) (fit : Fits j (b/8) 280) :=
      f.load_disj (a:=word v 4+BitVec.ofNat 64 j) (n:=b) hl.cache.buffers.origin.injective (fit.read stack.read).1 (away j b yes)
    have ptr : word (queryArgs v m) 5=memLoad m (word v 4+112) 64 := by simp [word,queryArgs] <;> rfl
    have residual : word (queryArgs v m) 14=word v 14 := by simp [word,queryArgs]
    rw [sp]
    simp only [observed,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e <;> cases e
    · exact (sp0 ▸ h.desc.trans ptr).trans refers.ptr.symm
    · exact (sp0 ▸ h.cacheLayer).trans refers.cache.symm
    · exact fields.bound.trans refers.bound.symm
    · exact (sp0 ▸ h.offset).trans refers.offset.symm
    · exact (sp0 ▸ h.residual.trans residual).trans refers.residual.symm
    · exact fields.displacement.trans refers.displacement.symm
    · exact (keep 224 64 (by decide) ⟨by decide,by decide⟩).trans refers.hiddenPtr.symm
    · exact (keep 272 32 (by decide) ⟨by decide,by decide⟩).trans refers.hidden.symm
    · exact (keep 248 64 (by decide) ⟨by decide,by decide⟩).trans refers.hiddenBytes.symm
    · exact (keep 92 32 (by decide) ⟨by decide,by decide⟩).trans refers.dim.symm
    · exact (keep 176 64 (by decide) ⟨by decide,by decide⟩).trans refers.num.symm
    · exact fields.index.trans refers.index.symm
    · exact (keep 216 64 (by decide) ⟨by decide,by decide⟩).trans refers.stride.symm


theorem atHead {v a m n pos layer file q s W} (h : QKV.HeadInputs (queryArgs v m) a m n layer pos)
    (fields : AttentionNorm.Fields (word v 4) v pos n) (f : KeptBytes m n W)
    (hl : HeadLayout v m layer pos file q s) (away : ∀ i bits, (i,bits)∈stable → Outside (word v 4+BitVec.ofNat 64 i,bits/8) W)
    (sep : Apart m (Scores.model v m) 264 (word v 4) 280) : View v a (reference v m layer) n := by
  let cv := QKV.cacheArgs (queryArgs v m) m
  have sp0 : word (queryArgs v m) 4=word v 4 := by simp [word,queryArgs]
  have oldModel : QKV.model (queryArgs v m) m=Scores.model v m := by unfold QKV.model Scores.model; rw [sp0]
  have mod0 : Cache.model cv m=Scores.model v m := (QKV.cacheModel ..).trans oldModel
  have cs : word cv 4=word v 4 := (QKV.cacheSP ..).trans sp0
  have stack : Musl.Fmt.Region m (word v 4) 280 := cs ▸ hl.cache.buffers.stack
  have rdModel : Readable m (Scores.model v m) 264 := mod0 ▸ hl.cache.buffers.origin.model
  exact agree h fields f hl away (refers stack rdModel sep)

end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
