import ProvableZdr.Llama2c.Compute.Forward.Projection.Memory

namespace ProvableZdr.Llama2c.Compute.Forward.Projection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Every possible write is within user memory and disjoint from this buffer. -/
def Outside (b : Range) (writes : List Range) : Prop :=
  ∀ w ∈ writes, w.1.toNat+w.2 ≤ Memory.userLimit ∧ NumDisjoint b w

theorem Outside.field {m n b cap off bits writes} (h : Outside (b,cap) writes) (frame : KeptBytes m n writes)
    (map : AllInjective m) (buf : Readable m b cap) (room : Fits off (bits/8) cap) :
    memLoad n (b+BitVec.ofNat 64 off) bits = memLoad m (b+BitVec.ofNat 64 off) bits := by
  have pos := room.positive
  have fit := room.ending
  have addr := toNat_add_ofNat buf.1 (by omega : off < cap)
  apply frame.load_disj map (room.read buf).1
  intro w hw
  obtain ⟨user,apart⟩ := h w hw
  refine ⟨user,?_⟩
  unfold NumDisjoint at apart ⊢
  dsimp only at apart ⊢
  omega

/-- Matmul may follow another compute phase whose writes avoid the two
    descriptors and the global group-size word. The operand arrays need their
    permissions here, independently of the bytes computed by that phase. -/
theorem MemoryPre.after {cm π m n l writes} (p : MemoryPre cm π m l) (frame : KeptBytes m n writes)
    (input : Outside (l.inputDesc,16) writes) (weights : Outside (l.weightDesc,16) writes)
    (groupSize : Outside (Matmul.groupSize π,4) writes) : MemoryPre cm π n l := by
  refine ⟨p.layer,p.bottom,frame.readable p.stackR,frame.writable p.stackW,frame.readable p.file,
    frame.readable p.q,frame.readable p.scale,frame.writable p.dst,frame.readable p.input,
    frame.readable p.weight,?_,?_,?_,?_,frame.readable p.gsR,?_,p.gsStack,p.outStack,
    p.inputStack,p.weightStack,p.inputOut,p.weightOut,p.injective.of_space frame.space⟩
  · have same := input.field frame p.injective p.input (bits := 64) (off := 0) ⟨by decide,by decide⟩
    simpa using same.trans (by simpa using p.inputPtr)
  · exact (input.field frame p.injective p.input (off := 8) ⟨by decide,by decide⟩).trans p.inputScale
  · have same := weights.field frame p.injective p.weight (bits := 64) (off := 0) ⟨by decide,by decide⟩
    simpa using same.trans (by simpa using p.weightPtr)
  · exact (weights.field frame p.injective p.weight (off := 8) ⟨by decide,by decide⟩).trans p.weightScale
  · exact (frame.load_disj (n := 32) (a := Matmul.groupSize π) p.injective p.gsR.1 groupSize).trans p.gs

end ProvableZdr.Llama2c.Compute.Forward.Projection
