import ProvableZdr.Llama2c.Compute.Forward.Heads.Run

namespace ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Scores.Slots (slot)

theorem writesMember {v m pos left h x} (hx : x ∈ writesFrom v m pos left h) :
    ∃ i, h≤i ∧ i<h+left ∧ x ∈ stepWrites v m i pos := by
  induction left generalizing h with
  | zero => simp [writesFrom] at hx
  | succ k ih =>
    obtain thisHead|later := List.mem_append.mp hx
    · exact ⟨h,by omega,by omega,thisHead⟩
    · obtain ⟨i,lo,hi,hr⟩ := ih later; exact ⟨i,by omega,by omega,hr⟩

private theorem withinStack {cm π πe v m pos h x} (p : Input cm π πe v m pos) (hx : x ∈ stepWrites v m h pos) :
    x.1.toNat+x.2≤(word v 4).toNat+168 ∨ x=(Scores.headRow v m h,4*(pos+1)) ∨ x=(output v m h,512) := by
  let sp := word v 4
  have rd := p.initial.setup.addr.stack.read.1
  have bottom : 12≤sp.toNat := p.initial.bottom
  have ret : (sp-8).toNat=sp.toNat-8 := rsp_sub_toNat (by omega : 8≤sp.toNat)
  have lib : (sp-8-4).toNat=(sp-8).toNat-4 := rsp_sub_toNat (by omega : 4≤(sp-8).toNat)
  have bound (off len : Nat) (fit : Fits off len 168) : (slot sp off).toNat+len≤sp.toNat+168 := by
    have last := fit.ending
    have n := fit.positive
    have addr : (slot sp off).toNat=sp.toNat+off := toNat_add_ofNat rd (by omega : off<168)
    rw [addr,Nat.add_assoc]; exact Nat.add_le_add_left last _
  simp only [stepWrites,footprint,Scores.Slots.writes,Softmax.Scan.writes,Softmax.Scan.expWrites,Softmax.Exp.stackWrites,
    WeightedSum.Clear.writes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (bound 96 8 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 104 8 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 32 8 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 64 8 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 80 4 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 24 4 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 8 4 ⟨by decide,by decide⟩)
  · left; change (sp-8).toNat+8≤sp.toNat+168; omega
  · left; change (sp-8-4).toNat+4≤sp.toNat+168; omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (bound 8 8 ⟨by decide,by decide⟩)
  · exact Or.inl (bound 24 8 ⟨by decide,by decide⟩)
  · left; change (sp-8).toNat+8≤sp.toNat+168; omega
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (bound 72 4 ⟨by decide,by decide⟩)

/-- The complete attention loop preserves outer caller slots above its local
    scratch when the score and output buffers are disjoint from that frame. -/
theorem outerField {cm π πe v m n pos extent off bits} (p : Input cm π πe v m pos) (f : KeptBytes m n (writesFrom v m pos 32 0))
    (stack : Readable m (word v 4) extent) (fit : Fits off (bits/8) extent) (above : 168≤off)
    (apart : ∀ h<32, NumDisjoint (word v 4,extent) (Scores.headRow v m h,4*(pos+1)) ∧
      NumDisjoint (word v 4,extent) (output v m h,512)) :
    memLoad n (slot (word v 4) off) bits=memLoad m (slot (word v 4) off) bits := by
  have read := (fit.read stack).1
  have last := fit.ending
  have positive := fit.positive
  have addr : (slot (word v 4) off).toNat=(word v 4).toNat+off := toNat_add_ofNat stack.1 (by omega : off<extent)
  apply f.load_disj p.initial.setup.addr.stack.injective read
  intro x hx
  obtain ⟨h,_,hr,part⟩ := writesMember hx
  have h32 : h<32 := by omega
  have ends := p.initial.setup.addr.stack.read.1
  have subset {r : Range} (sep : NumDisjoint (word v 4,extent) r) : NumDisjoint (slot (word v 4) off,bits/8) r := by
    unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
  rcases withinStack p part with local_|rfl|rfl
  · exact ⟨by omega,Or.inr (by change x.1.toNat+x.2≤(slot (word v 4) off).toNat; omega)⟩
  · exact ⟨(p.slice h h32).scores.1,subset (apart h h32).1⟩
  · exact ⟨(p.slice h h32).output.1,subset (apart h h32).2⟩

end ProvableZdr.Llama2c.Compute.Forward.Heads.Layer
