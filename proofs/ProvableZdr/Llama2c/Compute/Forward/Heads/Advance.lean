import ProvableZdr.Llama2c.Compute.Forward.Heads.Entry

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Scores.Slots (slot)

def stepWrites (v : Regs) (m : KernelData) (h pos : Nat) := footprint v m h pos ++ [(word v 4+72,4)]

/-- Carry the original caller fields and the whole transformer descriptor
    across the score stores, normalized scores, output and counter update. -/
theorem advance {cm π πe v u w m n k h pos} (p : Input cm π πe v m pos) (s : State v u m n h)
    (hr : h<32) (ready : Head.Entry cm π πe u n h pos) (r : Head.Advanced u w n h pos)
    (number : memLoad k (word u 4+72) 32=BitVec.ofNat 32 (h+1))
    (f : KeptBytes n k (Head.writes u n h pos ++ [(word u 4+72,4)])) :
    State v w m k (h+1) := by
  obtain ⟨W,old⟩ := s.frame
  have ptr := s.pointers
  let ref := p.initial
  have low := ref.setup.addr.stack.read.1
  have sp72 : (word v 4+72).toNat=(word v 4).toNat+72 := toNat_add_ofNat low (by decide : 72<168)
  have wr : Writable cm m (word v 4+72) 4 := (⟨by decide,by decide⟩ : Fits 72 4 168).write ref.setup.addr.stack.write
  have count := number
  rw [s.sp] at count
  refine ⟨r.sp.trans s.sp,r.width,r.bytes,?_,r.df.trans s.df,r.controls.trans s.controls,count,?_,?_,⟨_,old.trans f⟩⟩
  · rw [r.cursor,s.cursor,Nat.mul_add,BitVec.ofNat_add]; rfl
  · intro off bits fit safe_
    have both := safe_
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at both
    obtain ⟨local_,away⟩ := both
    have addr : (slot (word v 4) off).toNat=(word v 4).toNat+off :=
      toNat_add_ofNat low (by have := fit.positive; have := fit.ending; omega)
    have rd := fit.read ref.setup.addr.stack.read
    apply Eq.trans _ (s.stack off bits fit safe_)
    apply f.load (old.readable rd).1
    intro x hx
    rcases List.mem_append.mp hx with stores|single
    · rw [← s.sp]; exact Head.fieldApart ready fit local_ x stores
    · obtain rfl := List.mem_singleton.mp single
      rw [s.sp]
      apply Apart.of_space' old.space
      apply ref.setup.addr.stack.injective.apart rd.1 wr.1
      change (slot (word v 4) off).toNat+bits/8≤(word v 4+72).toNat ∨
        (word v 4+72).toNat+4≤(slot (word v 4) off).toNat
      omega
  · intro off bits fit
    have rd := fit.read ref.model
    have bound := fit.ending
    have positive := fit.positive
    have addr : (slot (Scores.model v m) off).toNat=(Scores.model v m).toNat+off :=
      toNat_add_ofNat ref.model.1 (by omega : off<264)
    apply Eq.trans _ (s.model off bits fit)
    apply f.load (old.readable rd).1
    intro x hx
    apply Apart.of_space' old.space
    have full : Apart m (Scores.model v m) 264 x.1 x.2 := by
      rcases List.mem_append.mp hx with stores|single
      · rw [ptr.writes] at stores; exact (p.slice h hr).model x stores
      · obtain rfl := List.mem_singleton.mp single
        rw [s.sp]; dsimp only; exact ref.modelStack.sub low (by omega) (by omega)
    unfold slot at addr
    exact (full.symm.sub ref.model.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
