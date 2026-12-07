import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Prepare

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

structure Fields (sp : BitVec 64) (v : Regs) (pos : Nat) (n : KernelData) : Prop where
  stride : memLoad n (sp+16) 64=word v 5
  count : memLoad n (sp+144) 64=word v 13+1
  displacement : memLoad n (sp+200) 64=word v 10
  index : memLoad n (sp+184) 64=word v 8
  position : memLoad n (sp+256) 64=word v 13
  packedBytes : memLoad n (sp+160) 64=BitVec.ofNat 64 (16*((pos+1)/4))
  bound : memLoad n (sp+192) 32=(word v 9).setWidth 32
  divisor : memLoad n (sp+196) 32=scalar v

theorem prepFields {v pos m} (p : Musl.Fmt.Region m (word v 4) 264) (release : pos<512) :
    Fields (word v 4) v pos (Slot.record (word v 4) m (prepSlots v pos)) := by
  have read (i bits : Nat) (fit : Fits i (bits/8) 264)
      (safe : (prepSlots v pos).all (fun s => decide (Slot.Valid 264 i bits s))=true) :=
    Slot.load p fit (prepSlots v pos) (fun s hs => of_decide_eq_true ((List.all_eq_true.mp safe) s hs))
  constructor
  · exact read 16 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact read 144 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact read 200 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact read 184 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact read 256 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact (read 160 64 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])).trans (packed_eq release)
  · exact read 192 32 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])
  · exact read 196 32 ⟨by decide,by decide⟩ (by simp [prepSlots, Slot.Valid])

theorem Fields.of_held {sp v w pos n} (p : Fields sp w pos n) (r : Held v w) : Fields sp v pos n :=
  ⟨p.stride.trans r.kept.2.1,p.count.trans (congrArg (·+1) r.kept.2.2.2.1),p.displacement.trans r.r10,
    p.index.trans r.r8,p.position.trans r.kept.2.2.2.1,p.packedBytes,p.bound.trans r.r9,p.divisor.trans r.divisor⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
