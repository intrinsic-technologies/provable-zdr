import ProvableZdr.Mallocng.AllocSlot.StackSlice
import ProvableZdr.Mallocng.AllocSlot.RecursiveSpills

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective NumDisjoint Range)
open ProvableZdr.Llama2c.StackWords (slot)

def recursiveWindow (rsp : BitVec 64) : Range := (rsp-96,128)

/-- The outer locals, inner return address and next allocator frame occupy
a contiguous part of the public scratch window. -/
structure RecursiveSite (H : HeapState) (m : KernelData) (rsp : BitVec 64) : Prop where
  depth : 96≤rsp.toNat
  align : rsp.toNat % 16=0
  rd : Readable m (rsp-96) 128
  wr : Writable image.code m (rsp-96) 128
  ctx : NumDisjoint (ctxAddr,ctxSize) (recursiveWindow rsp)
  regions : ∀ r∈H.regions,NumDisjoint r.range (recursiveWindow rsp)
  statics : ∀ f∈rodataFields++globalFields,NumDisjoint f.range (recursiveWindow rsp)

theorem RecursiveSite.window {H m rsp} (h : RecursiveSite H m rsp) : RecursiveWindow rsp := by
  have base : (rsp-96).toNat=rsp.toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat h.depth
  have low := h.rd.1
  have room := h.depth
  exact ⟨by omega,by omega⟩

theorem RecursiveSite.inside {H m rsp} (h : RecursiveSite H m rsp) :
    Within (rsp-8,40) (recursiveWindow rsp) := by
  have base : (rsp-96).toNat=rsp.toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat h.depth
  have lower := h.window.words.1
  have room := h.depth
  constructor <;> dsimp only [recursiveWindow] <;> omega

theorem RecursiveSite.access {H m} {v : Regs} (h : RecursiveSite H m (word v 4))
    {w : Range} (hw : w∈recursiveWrites v) :
    Readable m w.1 w.2 ∧ Writable image.code m w.1 w.2 := by
  have site := (h.window.site hw).trans h.inside
  exact ⟨h.rd.sub site.1 site.2,h.wr.sub site.1 site.2⟩

/-- At the real recursive entry, the return tag is valid and the callee has six
distinct readable and writable save slots, separated from every heap field. -/
theorem RecursiveSite.entry {H m v u} (h : RecursiveSite H m (word v 4)) (inj : AllInjective m) (regs : RecursiveCallRegs v u) :
    let c : Call := ⟨u,nestedCallMem v m⟩
    c.Returnable ∧ SlotStack c H := by
  intro c
  have k := recursiveCall_kept v m
  have sp : c.rsp=word v 4-8 := regs.rsp
  have room := h.depth
  have addr := h.window.words.1
  have inner : c.rsp.toNat=(word v 4).toNat-8 := (congrArg BitVec.toNat sp).trans addr
  have pw := h.access (show (word v 4-8,8)∈recursiveWrites v by simp [recursiveWrites])
  have cw := h.access (show (word v 4+24,8)∈recursiveWrites v by simp [recursiveWrites])
  have sw := h.access (show (word v 4+16,4)∈recursiveWrites v by simp [recursiveWrites])
  have tag := (recursiveCall_words v m inj h.window cw.2 sw.2 pw.2).2.2
  have returnable : c.Returnable := by
    refine ⟨sp ▸ k.readable pw.1,?_⟩
    change (memLoad (nestedCallMem v m) c.rsp 64).toNat<Memory.userLimit
    rw [sp,tag];decide
  refine ⟨returnable,SlotStack.of_slice c (recursiveWindow (word v 4)) (inj.of_space k.space)
    (by omega) (by have := h.align;omega) (k.readable h.rd) (k.writable h.wr) ?_ h.ctx h.regions h.statics⟩
  intro i
  have pos : (slot c i).toNat=c.rsp.toNat-8*i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by have := i.isLt;omega)
  have floor : (word v 4-96).toNat=(word v 4).toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat room
  have := i.isLt
  constructor <;> dsimp only [recursiveWindow] <;> omega

end ProvableZdr.Mallocng.AllocSlot
