import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Guards

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img ProvableZdr.Spec.Llama2c
set_option maxRecDepth 24000
set_option maxHeartbeats 450000

private theorem afterOp {n m arity} {op : OpOn KernelData arity} {xs : Vector (Fin n) arity}
    {more : Ops (OpOn KernelData) (n+1) m} {v w k u}
    (ran : (Ops.letOp op xs more).eval (dialect code) v k = some (w,u)) :
    ∃ value mid, more.eval (dialect code) (v.push value) mid = some (w,u) := by
  simp only [Ops.eval] at ran
  split at ran
  · exact ⟨_,_,ran⟩
  · contradiction

local macro "lock_with_output" n:num off:num : tactic => `(tactic|
  (intro s v w k u regs ran
   have read := congrArg (Value.get 64) (regs $n $n (by decide +kernel)).choose_spec
   change v[$n].get 64 = gprOf s $n at read
   obtain ⟨value,mid,rest⟩ := afterOp ran
   have line := exec_tail rest
   simp only [cfg_eval] at line
   first
   | (change InLine ((v.push value)[$n].get 64 + $off) 4 at line
      rw [Vector.getElem_push_lt (by decide),read] at line
      exact line)
   | (change InLine ((v.push value)[$n].get 64) 4 at line
      rw [Vector.getElem_push_lt (by decide),read] at line
      change InLine (gprOf s $n + BitVec.ofNat 64 0) 4
      simpa only [BitVec.add_zero] using line)))

theorem libcFree20 : GuardedBlock (Fn.__libc_free.instrs_b20 place___libc_free) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 3 28
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem lock1 : GuardedBlock (Fn.__lock.instrs_b1 place___lock) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 7 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem lock6 : GuardedBlock (Fn.__lock.instrs_b6 place___lock) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 7 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem lock10 : GuardedBlock (Fn.__lock.instrs_b10 place___lock) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 7 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem lock12 : GuardedBlock (Fn.__lock.instrs_b12 place___lock) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 7 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem unlock2 : GuardedBlock (Fn.__unlock.instrs_b2 place___unlock) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 7 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem nontrivialFree12 : GuardedBlock (Fn.nontrivial_free.instrs_b12 place_nontrivial_free) := by
  intro _
  apply Guarded.cons
  · intro s v w k u regs ran
    have read := congrArg (Value.get 64) (regs 3 3 (by decide +kernel)).choose_spec
    change v[3].get 64 = gprOf s 3 at read
    have line := exec_tail ran
    simp only [cfg_eval] at line
    change InLine (v[3].get 64 + 28) 4 at line
    rw [read] at line
    exact line
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem nontrivialFree57 : GuardedBlock (Fn.nontrivial_free.instrs_b57 place_nontrivial_free) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 9 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

theorem allocSlot12 : GuardedBlock (Fn.alloc_slot.instrs_b12 place_alloc_slot) := by
  intro _
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  apply Guarded.cons
  · lock_with_output 9 0
  apply Guarded.cons (ordinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
