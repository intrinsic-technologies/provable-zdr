import ProvableZdr.Llama2c.Compute.Forward.Scores.Slots

namespace ProvableZdr.Llama2c.Compute.Forward.Scores.Slots
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The four disjoint eight-byte slots installed by block 46. -/
def untouched (off len : Nat) : Bool :=
  [96,104,32,64].all (fun j => decide (off+len≤j ∨ j+8≤off))

private theorem member {r sp} (h : r ∈ writes sp) :
    ∃ j ∈ [96,104,32,64], r=(slot sp j,8) := by
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨96,by decide,rfl⟩
  · exact ⟨104,by decide,rfl⟩
  · exact ⟨32,by decide,rfl⟩
  · exact ⟨64,by decide,rfl⟩

theorem unchanged {cm m n sp} (s : Stack cm m sp) (f : KeptBytes m n (writes sp)) {off bits : Nat}
    (fit : Fits off (bits/8) 168) (safe : untouched off (bits/8)=true) :
    memLoad n (slot sp off) bits=memLoad m (slot sp off) bits := by
  apply f.load_disj s.injective (fit.read s.read).1
  intro r hr
  obtain ⟨j,hj,rfl⟩ := member hr
  have known : ∀ i ∈ [96,104,32,64], i+8≤168 := by simp
  have inStore := known j hj
  have readPos := fit.positive
  have readBound := fit.ending
  have sa := toNat_add_ofNat s.read.1 (by omega : j<168)
  have ra := toNat_add_ofNat s.read.1 (by omega : off<168)
  have sep := of_decide_eq_true (List.all_eq_true.mp safe j hj)
  dsimp only [NumDisjoint,slot]
  rw [sa,ra]; have := s.read.1; omega

theorem external {cm m n sp} (s : Stack cm m sp) (f : KeptBytes m n (writes sp)) {a bits}
    (read : Readable m a (bits/8)) (away : Apart m a (bits/8) sp 168) : memLoad n a bits=memLoad m a bits := by
  apply f.load read.1
  intro r hr
  obtain ⟨j,hj,rfl⟩ := member hr
  have known : ∀ i ∈ [96,104,32,64], i+8≤168 := by simp
  have bound := known j hj
  have a := toNat_add_ofNat s.read.1 (by omega : j<168)
  apply away.sub s.read.1 <;> dsimp only [slot] <;> omega

end ProvableZdr.Llama2c.Compute.Forward.Scores.Slots
