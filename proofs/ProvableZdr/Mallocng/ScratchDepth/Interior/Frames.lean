import ProvableZdr.Mallocng.ScratchDepth.Interior.Instruction

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

/-- Each VM call frame records its caller function and continuation. Their depth is
    the displacement to restore when this particular frame is popped. -/
inductive Frames (depthAt : Sym → Nat → Nat) (entry : BitVec 64) (outer : List (Frame KernelData)) :
    BitVec 64 → List (Frame KernelData) → Prop where
  | root : Frames depthAt entry outer entry outer
  | call {base stack fn cont pc} (parent : Frames depthAt entry outer base stack)
      (room : depthAt fn cont + 8 ≤ base.toNat) :
      Frames depthAt entry outer (base - BitVec.ofNat 64 (depthAt fn cont + 8))
        (.call fn cont pc :: stack)

theorem Frames.base_le {depthAt entry outer base stack} (frames : Frames depthAt entry outer base stack) :
    base.toNat ≤ entry.toNat := by
  induction frames with
  | root => exact Nat.le_refl _
  | @call base stack fn cont pc parent room ih =>
    have fits : (BitVec.ofNat 64 (depthAt fn cont + 8)).toNat = depthAt fn cont + 8 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room base.isLt)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,fits]; exact room),fits]
    omega

theorem Frames.root_or_nested {depthAt entry outer base stack}
    (frames : Frames depthAt entry outer base stack) :
    (base = entry ∧ stack = outer) ∨ outer.length < stack.length := by
  induction frames with
  | root => exact .inl ⟨rfl,rfl⟩
  | call _ _ ih =>
    refine .inr ?_
    rcases ih with ⟨_,rfl⟩ | lt <;> simp_all <;> omega

/-- The first pop restores exactly the depth of its saved continuation.
    An invocation whose stack already equals its caller stack has no such pop. -/
theorem Frames.pop {depthAt entry outer base fn cont pc stack}
    (frames : Frames depthAt entry outer base (.call fn cont pc :: stack))
    (nested : outer.length < (.call fn cont pc :: stack).length) :
    ∃ parent, Frames depthAt entry outer parent stack ∧ depthAt fn cont + 8 ≤ parent.toNat ∧
      base + 8 = parent - BitVec.ofNat 64 (depthAt fn cont) := by
  cases frames with
  | root => exact False.elim ((Nat.lt_irrefl _) nested)
  | @call parent _ _ _ _ previous room =>
    refine ⟨parent,previous,room,?_⟩
    rw [BitVec.ofNat_add]
    bv_omega

theorem Frames.physical_le {depthAt entry outer base stack depth s}
    (frames : Frames depthAt entry outer base stack) (physical : AtDepth base depth s) :
    (rsp s).toNat ≤ entry.toNat :=
  Nat.le_trans physical.le frames.base_le

end ProvableZdr.Mallocng.ScratchDepth.Interior
