import ProvableZdr.Llama2c.Musl.Fn.TrinkleEntry

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def TrinkleCall.bottom (c : TrinkleCall) := c.rsp-1360

/-- Six spills, 1000 bytes of local space, the cycle return PC and its
304-byte frame below RSP. Two incoming stack arguments lie above the return PC. -/
structure Stack (c : TrinkleCall) : Prop where
  low : 1360 ≤ c.rsp.toNat
  read : Readable c.mem c.bottom 1384
  write : Writable code c.mem c.bottom 1360
  injective : AllInjective c.mem

theorem Stack.bottomNat {c} (s : Stack c) : c.bottom.toNat=c.rsp.toNat-1360 := rsp_sub_toNat s.low

theorem Stack.slotNat {c} (s : Stack c) (i : Slot) : (slot c.toCall i).toNat=c.rsp.toNat-8*i.val :=
  rsp_sub_toNat (by have := i.isLt; have := s.low; omega)

theorem Stack.slotInside {c} (s : Stack c) (i : Slot) :
    c.bottom.toNat ≤ (slot c.toCall i).toNat ∧ (slot c.toCall i).toNat+8 ≤ c.bottom.toNat+1368 := by
  rw [s.bottomNat,s.slotNat]; have := i.isLt; have := s.low; omega

theorem Stack.positiveInside {c} (s : Stack c) (i : Slot) (nz : i≠0) :
    (slot c.toCall i).toNat+8 ≤ c.bottom.toNat+1360 := by
  have nonzero : i.val≠0 := fun eq => nz (Fin.ext eq)
  rw [s.bottomNat,s.slotNat]; have := i.isLt; have := s.low; omega

theorem Stack.room {c} (s : Stack c) : Room 170 c.toCall := by
  have rd (i : Slot) := s.read.sub (s.slotInside i).1 (Nat.le_trans (s.slotInside i).2 (by omega : c.bottom.toNat+1368 ≤ c.bottom.toNat+1384))
  refine ⟨rd,fun i nz => s.write.sub (s.slotInside i).1 (s.positiveInside i nz),?_⟩
  intro i j diff
  apply s.injective.apart (rd i).1 (rd j).1
  change (slot c.toCall i).toNat+8 ≤ (slot c.toCall j).toNat ∨ (slot c.toCall j).toNat+8 ≤ (slot c.toCall i).toNat
  simp only [s.slotNat]
  have ne : i.val≠j.val := fun eq => diff (Fin.ext eq)
  have := i.isLt; have := j.isLt; have := s.low; omega

/-- An input separated from the callee scratch satisfies the stronger staged
load condition used by the prologue. This also covers mask words on the caller's stack. -/
theorem Stack.input {c p n x} (s : Stack c) (rd : Readable c.mem p (n/8))
    (val : memLoad c.mem p n=x) (apart : NumDisjoint (p,n/8) (c.bottom,1360)) : Input c p n x := by
  have sep := s.injective.apart rd.1 s.write.1 apart
  exact ⟨rd,val,fun i nz => sep.sub s.write.1 (s.slotInside i).1 (s.positiveInside i nz)⟩

def Scratch.byteOffset : Scratch → Nat
  | .pc => 304 | .high => 320 | .offset => 352 | .count => 372 | .path i => 392+8*i.val

def Scratch.bytes : Scratch → Nat | .count => 4 | _ => 8

theorem scratchAddr (c : TrinkleCall) (s : Scratch) :
    c.table.range s=(c.bottom+BitVec.ofNat 64 s.byteOffset,s.bytes) := by
  cases s with
  | path i =>
    simp only [Table.range,Table.pathSlot,TrinkleCall.table,TrinkleCall.bottom,Scratch.byteOffset,Scratch.bytes,
      BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow]
    congr 1
    change c.rsp-1048+80+BitVec.ofNat 64 i.val*8=c.rsp-1360+(392+8*BitVec.ofNat 64 i.val)
    rw [BitVec.mul_comm]; bv_omega
  | pc => change (c.rsp-1048-8,8)=(c.rsp-1360+304,8); congr 1; bv_omega
  | high => change (c.rsp-1048+8,8)=(c.rsp-1360+320,8); congr 1; bv_omega
  | offset => change (c.rsp-1048+40,8)=(c.rsp-1360+352,8); congr 1; bv_omega
  | count => change (c.rsp-1048+60,4)=(c.rsp-1360+372,4); congr 1; bv_omega

theorem Scratch.inside (s : Scratch) : s.byteOffset+s.bytes ≤ 568 := by
  cases s with
  | path i => change 392+8*i.val+8 ≤ 568; have := i.isLt; omega
  | _ => decide

theorem Scratch.distinct {s b : Scratch} (diff : s≠b) :
    s.byteOffset+s.bytes ≤ b.byteOffset ∨ b.byteOffset+b.bytes ≤ s.byteOffset := by
  cases s <;> cases b <;> simp only [Scratch.byteOffset,Scratch.bytes] <;> first
    | exact False.elim (diff rfl)
    | omega
    | rename_i i j
      have ne : i.val≠j.val := fun eq => diff (congrArg Scratch.path (Fin.ext eq))
      omega

theorem Stack.scratchNat {c} (s : Stack c) (a : Scratch) :
    (c.table.range a).1.toNat=c.bottom.toNat+a.byteOffset ∧ (c.table.range a).2=a.bytes := by
  rw [scratchAddr]; exact ⟨toNat_add_ofNat s.read.1 (by have := a.inside; omega),rfl⟩

theorem Stack.scratchRead {c} (s : Stack c) (a : Scratch) :
    Readable c.mem (c.table.range a).1 (c.table.range a).2 := by
  have ⟨addr,n⟩ := s.scratchNat a
  apply s.read.sub <;> rw [addr] <;> have := a.inside <;> omega

theorem Stack.scratchWrite {c} (s : Stack c) (a : Scratch) :
    Writable code c.mem (c.table.range a).1 (c.table.range a).2 := by
  have ⟨addr,n⟩ := s.scratchNat a
  apply s.write.sub <;> rw [addr] <;> have := a.inside <;> omega

theorem Stack.scratchApart {c} (s : Stack c) (a b : Scratch) (ne : a≠b) :
    Apart c.mem (c.table.range a).1 (c.table.range a).2 (c.table.range b).1 (c.table.range b).2 := by
  apply s.injective.apart (s.scratchRead a).1 (s.scratchRead b).1
  obtain ⟨x,n⟩ := s.scratchNat a
  obtain ⟨y,k⟩ := s.scratchNat b
  have := Scratch.distinct ne
  change (c.table.range a).1.toNat+(c.table.range a).2 ≤ (c.table.range b).1.toNat ∨ _
  change _ ∨ (c.table.range b).1.toNat+(c.table.range b).2 ≤ (c.table.range a).1.toNat
  omega

end ProvableZdr.Llama2c.Trinkle
