import ProvableZdr.Llama2c.Compute.Forward.Head.Body

namespace ProvableZdr.Llama2c.Compute.Forward.Head
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Scores.Slots (slot)

def localWrites : List (Nat × Nat) := [(96,8),(104,8),(32,8),(64,8),(80,4),(24,4),(8,4),(8,8),(24,8)]
def localSafe (off len : Nat) := localWrites.all fun r => decide (off+len≤r.1 ∨ r.1+r.2≤off)

/-- Each write by one head is in the caller frame, in the twelve bytes below
    RSP, in this head's score prefix, or in its 512-byte output. -/
theorem member {v m h pos x} (hx : x ∈ writes v m h pos) :
    (∃ pair ∈ localWrites, x=(slot (word v 4) pair.1,pair.2)) ∨
    x=(word v 4-8,8) ∨ x=(word v 4-8-4,4) ∨ x=(Scores.headRow v m h,4*(pos+1)) ∨ x=(headOutput v m,512) := by
  simp only [writes,Scores.Slots.writes,Softmax.Scan.writes,Softmax.Scan.expWrites,Softmax.Exp.stackWrites,
    WeightedSum.Clear.writes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨(96,8),by decide,rfl⟩
  · exact Or.inl ⟨(104,8),by decide,rfl⟩
  · exact Or.inl ⟨(32,8),by decide,rfl⟩
  · exact Or.inl ⟨(64,8),by decide,rfl⟩
  · exact Or.inl ⟨(80,4),by decide,rfl⟩
  · exact Or.inl ⟨(24,4),by decide,rfl⟩
  · exact Or.inl ⟨(8,4),by decide,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl ⟨(8,8),by decide,rfl⟩
  · exact Or.inl ⟨(24,8),by decide,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem localBounds {i : Nat × Nat} (hi : i ∈ localWrites) : i.1<168 ∧ i.1+i.2≤168 := by
  have checked : localWrites.all (fun r => decide (r.1<168 ∧ r.1+r.2≤168))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked i hi)

theorem fieldApart {cm π πe v m h pos off len} (p : Entry cm π πe v m h pos)
    (fit : Fits off len 168) (safe : localSafe off len=true) :
    ∀ x ∈ writes v m h pos, Apart m (slot (word v 4) off) len x.1 x.2 := by
  let sp := word v 4
  have low := p.setup.addr.stack.read.1
  have bound := fit.ending
  have positive := fit.positive
  have start : (slot sp off).toNat=sp.toNat+off := toNat_add_ofNat low (by omega : off<168)
  have bottom : 12≤sp.toNat := p.bottom
  have ret : (sp-8).toNat=sp.toNat-8 := rsp_sub_toNat (by omega : 8≤sp.toNat)
  have scratch : (sp-8-4).toNat=(sp-8).toNat-4 := rsp_sub_toNat (by omega : 4≤(sp-8).toNat)
  have read := (fit.read p.setup.addr.stack.read).1
  intro x hx
  rcases member hx with ⟨j,hj,rfl⟩|rfl|rfl|rfl|rfl
  · obtain ⟨room,ending⟩ := localBounds hj
    have addr : (slot sp j.1).toNat=sp.toNat+j.1 := toNat_add_ofNat low room
    have apart := of_decide_eq_true (List.all_eq_true.mp safe j hj)
    apply p.setup.addr.stack.injective.apart read
    · change (slot sp j.1).toNat+j.2≤Memory.userLimit; change sp.toNat+168≤Memory.userLimit at low; omega
    · change (slot sp off).toNat+len≤(slot sp j.1).toNat ∨ (slot sp j.1).toNat+j.2≤(slot sp off).toNat
      omega
  · apply p.setup.addr.stack.injective.apart read p.exp.retRead.1 (Or.inr ?_)
    change (sp-8).toNat+8≤(slot sp off).toNat; omega
  · apply p.setup.addr.stack.injective.apart read p.exp.scratchRead.1 (Or.inr ?_)
    change (sp-8-4).toNat+4≤(slot sp off).toNat; omega
  · exact (p.buffers.apart.sub low (by change sp.toNat≤(slot sp off).toNat; omega)
      (by change (slot sp off).toNat+len≤sp.toNat+168; omega)).symm
  · apply p.setup.addr.stack.injective.apart read p.output.1
    change (slot sp off).toNat+len≤(headOutput v m).toNat ∨ (headOutput v m).toNat+512≤(slot sp off).toNat
    have out := p.separateStack
    change sp.toNat+168≤(headOutput v m).toNat ∨ (headOutput v m).toNat+512≤sp.toNat at out
    omega

theorem field {cm π πe v m n h pos off bits} (p : Entry cm π πe v m h pos) (f : KeptBytes m n (writes v m h pos))
    (fit : Fits off (bits/8) 168) (safe : localSafe off (bits/8)=true) :
    memLoad n (slot (word v 4) off) bits=memLoad m (slot (word v 4) off) bits :=
  f.load (fit.read p.setup.addr.stack.read).1 (fieldApart p fit safe)

end ProvableZdr.Llama2c.Compute.Forward.Head
