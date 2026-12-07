import ProvableZdr.Llama2c.Compute.Forward.Entry.Embedding
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def copySlots (c : Call) (pos : Nat) := entrySlots c ++ dimSlots pos ++ embedSlots

theorem copySlots_record (c : Call) (pos : Nat) : Slot.record (sp c) c.mem (copySlots c pos)=copyStore c pos := by
  simp only [copySlots,copyStore,dimStore,initialStore,Slot.record,List.foldl_append]

structure Locals (c : Call) (pos : Nat) (n : KernelData) : Prop where
  model : memLoad n (sp c+56) 64=Entry.model c
  position : memLoad n (sp c+76) 32=BitVec.ofNat 32 pos
  dim : memLoad n (sp c+92) 32=4096
  kvDim : memLoad n (sp c+136) 32=4096
  dim64 : memLoad n (sp c+216) 64=4096
  groups : memLoad n (sp c+140) 32=1
  hidden : memLoad n (sp c+272) 32=11008
  headWidth : memLoad n (sp c+8) 32=128
  bytes : memLoad n (sp c+168) 64=16384

/-- Recover the actual dimension, position, head width and pointer fields
    written by the three entry blocks. -/
theorem locals {c : Call} (pos : Nat) (p : Musl.Fmt.Region c.mem (sp c) 368) : Locals c pos (copyStore c pos) := by
  have read (off bits : Nat) (fit : Fits off (bits/8) 368)
      (ok : (copySlots c pos).all (fun s => decide (Slot.Valid 368 off bits s))=true) :=
    Slot.load p (bits:=bits) fit (copySlots c pos) (fun s hs => of_decide_eq_true ((List.all_eq_true.mp ok) s hs))
  rw [← copySlots_record]
  constructor
  · exact read 56 64 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 76 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 92 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 136 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 216 64 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 140 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 272 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 8 32 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])
  · exact read 168 64 ⟨by decide,by decide⟩ (by simp [copySlots,entrySlots,pushes,dimSlots,dimsBeforeHidden,embedSlots,Slot.Valid])

theorem Locals.after {c pos m n writes} (p : Locals c pos m) (rd : Readable m (sp c) 368) (map : AllInjective m)
    (f : KeptBytes m n writes) (away : Projection.Outside (sp c,368) writes) : Locals c pos n := by
  have field (off bits : Nat) (fit : Fits off (bits/8) 368) := away.field f map rd fit
  exact ⟨(field 56 64 ⟨by decide,by decide⟩).trans p.model,(field 76 32 ⟨by decide,by decide⟩).trans p.position,
    (field 92 32 ⟨by decide,by decide⟩).trans p.dim,(field 136 32 ⟨by decide,by decide⟩).trans p.kvDim,
    (field 216 64 ⟨by decide,by decide⟩).trans p.dim64,(field 140 32 ⟨by decide,by decide⟩).trans p.groups,
    (field 272 32 ⟨by decide,by decide⟩).trans p.hidden,(field 8 32 ⟨by decide,by decide⟩).trans p.headWidth,
    (field 168 64 ⟨by decide,by decide⟩).trans p.bytes⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
