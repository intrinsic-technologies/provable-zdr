import ProvableZdr.Llama2c.Compute.Forward.Entry.Run

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 18000

structure LayerLocals (c : Call) (pos : Nat) (m : KernelData) : Prop extends Locals c pos m where
  bound : memLoad m (sp c+40) 32=127
  count : memLoad m (sp c+88) 32=BitVec.ofNat 32 (pos+1)
  kvPosition : memLoad m (sp c+232) 64=BitVec.ofNat 64 (pos*4096)
  stride : memLoad m (sp c+48) 64=16384
  width : memLoad m (sp c+120) 64=128
  headBytes : memLoad m (sp c+240) 64=512
  last : memLoad m (sp c+152) 64=BitVec.ofNat 64 (4*pos)
  hiddenBytes : memLoad m (sp c+248) 64=44032
  layer : memLoad m (sp c+176) 64=0
  input : memLoad m (sp c+112) 64=Entry.model c+176
  layer32 : memLoad m (sp c+44) 32=0
  hiddenInput : memLoad m (sp c+224) 64=Entry.model c+192

local macro "prove_init_slot" : tactic => `(tactic| simp [initSlots,posSlots,strideSlots,stridePrefix,firstSlots,Slot.Valid])

/-- Read the complete release geometry at the first layer from the entry
    stores, including the two descriptors embedded in the transformer. -/
theorem Started.locals {c w n pos tok} (r : Started c w n pos tok) (stack : Musl.Fmt.Region n (sp c) 368) :
    LayerLocals c pos n := by
  obtain ⟨m,old,rfl⟩ := r.afterCopy
  have before := stack.ofSpace (Slot.frame (sp c) m (initSlots c pos)).space.symm
  have read (off bits : Nat) (fit : Fits off (bits/8) 368)
      (ok : (initSlots c pos).all (fun s => decide (Slot.Valid 368 off bits s))=true) :=
    Slot.load before (bits:=bits) fit (initSlots c pos) (fun s hs => of_decide_eq_true ((List.all_eq_true.mp ok) s hs))
  constructor
  · constructor
    · exact (read 56 64 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.model
    · exact (read 76 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.position
    · exact (read 92 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.dim
    · exact (read 136 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.kvDim
    · exact (read 216 64 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.dim64
    · exact (read 140 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.groups
    · exact (read 272 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.hidden
    · exact (read 8 32 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.headWidth
    · exact (read 168 64 ⟨by decide,by decide⟩ (by prove_init_slot)).trans old.bytes
  · exact read 40 32 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 88 32 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 232 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 48 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 120 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 240 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 152 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 248 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 176 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 112 64 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 44 32 ⟨by decide,by decide⟩ (by prove_init_slot)
  · exact read 224 64 ⟨by decide,by decide⟩ (by prove_init_slot)

end ProvableZdr.Llama2c.Compute.Forward.Entry
