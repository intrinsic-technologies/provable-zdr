import ProvableZdr.Mallocng.AllocSlot.Common
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.NtfDequeue
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals172

/-! The six register saves and the first read of `ctx.active[sc]` in `alloc_slot`. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call NumDisjoint AllInjective)
open ProvableZdr.Llama2c.StackWords

def spills (c : Call) : List (Fin 7 × BitVec 64) :=
  [(1, word c.args 15), (2, word c.args 14), (3, word c.args 13),
   (4, word c.args 12), (5, word c.args 5), (6, word c.args 3)]

def saved (c : Call) : KernelData := save c (spills c) c.mem

theorem spill_positive {c : Call} {p : Fin 7 × BitVec 64} (hp : p ∈ spills c) : p.1 ≠ 0 := by
  simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

private theorem ctx_rip :
    place_alloc_slot.pc Fn.alloc_slot.code 1 + 7 +
      BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 0) = ctxAddr := by decide +kernel

theorem active_index : ∀ sc, sc < 48 →
    let arg := BitVec.ofNat 64 sc
    (arg.setWidth 32).signExtend 64 = arg ∧
      ctxAddr + ((arg + 10) <<< 3) = activeAddr sc := by decide +kernel

/-- Registers after the prologue, including the aligned stack pointer consumed by
block 132 and the incoming direction flag. -/
structure Entered (c : Call) (H : HeapState) (sc : Nat) (u : Regs) : Prop where
  index : word u 1 = BitVec.ofNat 64 sc + 10
  head : word u 2 = H.active sc
  rsp : word u 4 = c.rsp - 88
  aligned : (word u 4).toNat % 16 = 0
  request : word u 7 = word c.args 6
  class12 : word u 12 = BitVec.ofNat 64 sc
  class14 : word u 14 = BitVec.ofNat 64 sc
  ctx : word u 15 = ctxAddr
  kept : ∀ i (hi : i < Reg.count), i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → i ≠ 12 → i ≠ 14 → i ≠ 15 → i ≠ 19 →
    u[i] = c.args[i]

set_option maxHeartbeats 500000 in
/-- The prologue selects block 131 (allocate a group) for a null head, and block 1
(read the available mask) otherwise. The six saved words are the only memory writes. -/
theorem b0_step {E H} (c : Call) (s : List (Frame KernelData)) (sc : Nat) (hsc : sc < 48)
    (arg : word c.args 7 = BitVec.ofNat 64 sc) (mem : HeapMem E c.mem H) (inj : AllInjective c.mem)
    (room : Room 6 c) (depth : 88 ≤ c.rsp.toNat) (align : c.rsp.toNat % 16 = 8)
    (off : ∀ i : Fin 7, i ≠ 0 → NumDisjoint (ctxAddr, ctxSize) (slot c i, 8)) :
    ∃ u, (blk 0 Fn.alloc_slot.b0 c.args c.mem s).blockStep image =
        .next (if H.active sc = 0 then blk 131 Fn.alloc_slot.b131 u (saved c) s
          else blk 1 Fn.alloc_slot.b1 u (saved c) s) ∧ Entered c H sc u := by
  obtain ⟨rd, head⟩ := active_fact mem hsc
  have kept := save_kept c (spills c) c.mem
  have read : Readable (saved c) (activeAddr sc) 8 := kept.readable rd
  have loadHead : memLoad (saved c) (activeAddr sc) 64 = H.active sc := by
    refine (kept.load_disj inj rd.1 ?_).trans head
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact ⟨(room.read p.1).1, NumDisjoint.within (activeAddr_within hsc)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (off p.1 (spill_positive hp))⟩
  have stackWrite (n : Nat) (i : Fin 7) (hi : i ≠ 0) :
      Writable image.code (save c ((spills c).take n) c.mem) (slot c i) 8 :=
    (save_kept c _ c.mem).writable (room.write i hi)
  obtain ⟨extend, address⟩ := active_index sc hsc
  change Value.get 64 c.args[7] = _ at arg
  have aligned := (metaFrame_aligned c.rsp depth).2 align
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b0_eval]
  simp only [ctx_rip, arg, extend, address, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  erw [ite_eq_left (stackWrite 0 1 (by decide)), ite_eq_left (stackWrite 1 2 (by decide)),
    ite_eq_left (stackWrite 2 3 (by decide)), ite_eq_left (stackWrite 3 4 (by decide)),
    ite_eq_left (stackWrite 4 5 (by decide)), ite_eq_left (stackWrite 5 6 (by decide)), ite_eq_left read]
  by_cases h : H.active sc = 0
  · have test : (memLoad (saved c) (activeAddr sc) 64 == 0) = true := beq_iff_eq.mpr (loadHead.trans h)
    simp only [ite_eq_left h]
    erw [ite_eq_left test]
    refine ⟨?_, ?step, ?regs⟩
    case step => alloc_slot_jump
    case regs =>
      exact ⟨rfl, loadHead, rfl, aligned, rfl, rfl, rfl, rfl, by alloc_slot_regs⟩
  · have test : ¬ (memLoad (saved c) (activeAddr sc) 64 == 0) = true := by
      rw [loadHead, beq_iff_eq]; exact h
    simp only [ite_eq_right h]
    erw [ite_eq_right test]
    refine ⟨?_, ?step, ?regs⟩
    case step => alloc_slot_jump
    case regs =>
      exact ⟨rfl, loadHead, rfl, aligned, rfl, rfl, rfl, rfl, by alloc_slot_regs⟩

end ProvableZdr.Mallocng.AllocSlot
