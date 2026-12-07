import ProvableZdr.Llama2c.Musl.Fn.SiftInput
import ProvableZdr.Llama2c.Musl.Fn.Cycle

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def pathIndex (p : List Nat) (i : Nat) := p.reverse.getD i 0

theorem Recorded.get {t m p} (stored : Recorded t m p) (i : Nat) (hi : i < p.length) :
    memLoad m (pathSlot t i) 64 = cell t.base (pathIndex p i) := by
  induction p with
  | nil => contradiction
  | cons j rest ih =>
    obtain ⟨atLast, older⟩ := stored
    simp only [pathIndex, List.reverse_cons, List.getD_eq_getElem?_getD]
    by_cases inside : i < rest.length
    · rw [List.getElem?_append_left (by simpa only [List.length_reverse] using inside)]
      exact ih older inside
    · have eq : i = rest.length := by simp only [List.length_cons] at hi; omega
      subst i
      rw [List.getElem?_append_right (by simp)]
      simpa using atLast

private theorem path_index {p : List Nat} {i : Nat} (hi : i < p.length) :
    pathIndex p i = p.reverse[i]'(by simpa using hi) := by
  simp [pathIndex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi : i < p.reverse.length)]

theorem path_inside {t u p} (tree : Path t u p) {i} (hi : i < p.length) :
    t.start ≤ pathIndex p i ∧ pathIndex p i < t.endIdx := by
  have inside : pathIndex p i ∈ p := by
    rw [path_index hi, ← List.mem_reverse]; exact List.getElem_mem ..
  have bounds := tree.bounds.2.1 _ inside
  have cont := tree.contains.1
  have last := u.root_inside.1
  have root := t.root_inside.2
  omega

theorem path_distinct {t u p} (tree : Path t u p) {i j} (hi : i < p.length) (hj : j < p.length)
    (diff : i ≠ j) : pathIndex p i ≠ pathIndex p j := by
  rw [path_index hi, path_index hj]
  have unique : p.reverse.Nodup := (List.reverse_perm p).nodup_iff.mpr tree.bounds.1
  exact fun h => diff (unique.eq_of_getElem_eq (by simpa using hi) (by simpa using hj) h)

def SiftCall.rotationMem (c : SiftCall) (m : KernelData) := memStore m (c.table.scratch .pc) (0x4103f0 : BitVec 64)

structure RotationArgs (c : SiftCall) (p : List Nat) (v w : Regs) : Prop where
  width : word w 7 = 16
  ar : word w 6 = c.table.sp+48
  count : ((word w 2).setWidth 32).toNat = p.length
  sp : word w 4 = c.table.sp-8
  df : w[22] = v[22]
  controls : savedControls w = savedControls v

set_option maxRecDepth 8192 in
theorem rotationCall (c : SiftCall) {p : List Nat} {v m}
    (live : AtCycle c.table p.length v) (layout : Layout c.table m) (small : p.length ≤ 22) :
    ∃ w, (block 11 Fn.sift.b11 v m []).blockStep image = .ofOption
      (Thread.enterFn image "cycle" w (c.rotationMem m) [.call "sift" 12 (some ⟨64,0x4103f0⟩)]) ∧
      RotationArgs c p v w := by
  rw [Thread.blockStep_enter lookup, Fn.sift.b11_eval]
  have sp : v[4].get 64 = c.table.sp := live.sp
  dsimp only
  rw [sp]
  erw [ite_eq_left layout.ar.read, ite_eq_left layout.width.read, ite_eq_left (layout.write .pc)]
  have pc : place_sift.pc Fn.sift.code 55 = 0x4103f0 := rfl
  rw [pc, layout.ar.value, layout.width.value]
  refine ⟨?_, ?called, ?regs⟩
  case called =>
    erw [Thread.transfer_call_fn]
    rfl
  case regs =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals try rfl
    change ((BitVec.setWidth 64 ((word v 5).setWidth 32)).setWidth 32).toNat = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, live.countReg]
    simp [Nat.mod_eq_of_lt (show p.length < 2^32 by omega)]

theorem pathSlot_addr (t : Table) (i : Nat) :
    t.sp+48+BitVec.ofNat 64 (8*i) = pathSlot t i := by
  simp only [pathSlot, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.mul_comm]; rfl

/-- Collapse the initial stores and search writes into the bounded caller-stack range. -/
theorem beforeRotation {c : SiftCall} (stk : Stack c) {m}
    (search : KeptBytes c.entryMem m c.table.writes) :
    KeptBytes c.mem (c.rotationMem m) [(c.bottom,1328)] := by
  have bound (i : Slot) (positive : i ≠ 0) : c.bottom.toNat ≤ (slot c.toCall i).toNat ∧
      (slot c.toCall i).toNat + 8 ≤ c.bottom.toNat+1328 := by
    exact ⟨(stk.slotInside i).1, by
      rw [stk.bottomNat, stk.slotNat]; have ne : i.val ≠ 0 := fun eq => positive (Fin.ext eq)
      have := stk.low; have := i.isLt; omega⟩
  have scratch (s : Scratch) := bound (scratchIndex s) (by
    intro eq
    have val := congrArg Fin.val eq
    change (scratchIndex s).val = 0 at val
    rcases scratch_index_bounds s with h | h <;> omega)
  have init := (KeptBytes.refl c.mem [(c.bottom,1328)]).absorb c.enter_kept (by
    intro w hw
    obtain ⟨⟨i,x⟩, member, rfl⟩ := List.mem_map.mp hw
    have pos : i ≠ 0 := by
      simp only [SiftCall.spills, SiftCall.locals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (h|h|h|h|h|h) | (h|h|h|h|h|h) <;> simp only [Prod.mk.injEq] at h <;> rw [h.1] <;> decide
    exact ⟨_, .head _, (bound i pos).1, (bound i pos).2, stk.write.1⟩)
  have loop := init.absorb search (by
    intro w hw
    have sw (s : Scratch) : c.bottom.toNat ≤ (c.table.scratch s).toNat ∧
        (c.table.scratch s).toNat+8 ≤ c.bottom.toNat+1328 := by rw [scratch_slot]; exact scratch s
    simp only [Table.writes, List.mem_cons, List.mem_ofFn] at hw
    rcases hw with rfl | ⟨j, rfl⟩
    · exact ⟨_, .head _, (sw .pc).1, (sw .pc).2, stk.write.1⟩
    · exact ⟨_, .head _, (sw (.path j)).1, (sw (.path j)).2, stk.write.1⟩)
  apply loop.extend (KeptBytes.store ..) (.head _) _ _ stk.write.1
  all_goals rw [scratch_slot]; first | exact (scratch .pc).1 | exact (scratch .pc).2

end ProvableZdr.Llama2c.Sift
