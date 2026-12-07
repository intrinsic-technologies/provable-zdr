import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileSites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHistory

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler
open Mallocng ScratchDepth.Interior Img

/-- Every allocating receipt ending at the physical FILE RET starts at
    this invocation's wrapper, even when many schedules visit that PC. -/
theorem checkpointChargedAtPop {l entry start outer now x d}
    (path : AllocatorInterior l instrs entry start outer now x)
    (ordinary : OrdinaryTravel.NoEntry l [] entry)
    (bound : AllocatorStackBound l instrs entry start outer) (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (size : (reg start.machine .rdi).toNat = 1264) {t}
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (classify : ∀ {p z}, AllocatorInterior l instrs entry start outer p z → publicAt l p →
      (atPrefix l p).RIP = 0x40639d ∧ WrapperEntry l entry p) :
    CheckpointAllocations l (now ++ [d]) now.length := by
  have anchor : entry <+: now := by
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  have unpaid := checkpointUnpaid path ordinary bound room (fun inside pub => (classify inside pub).2.rsp)
  apply CheckpointAllocations.step (fun a b n sub paid => (unpaid a b (some n) sub paid).elim)
  intro a n ret
  obtain ⟨turns,nonempty,eqn⟩ := ret.interval
  have pos := List.length_pos_iff.mpr nonempty
  have lengthEq := congrArg List.length eqn
  simp only [List.length_append,List.length_singleton] at lengthEq
  have le : a.length ≤ now.length := by omega
  have sub : a <+: now := List.prefix_of_prefix_length_le ⟨turns,eqn.symm⟩ (List.prefix_append now [d]) le
  obtain ⟨pc,at_,req⟩ := ret.entry
  have pub : publicAt l a := ⟨pc,some n,at_,req⟩
  by_cases early : a.length < entry.length
  · exact (ordinary a List.nil_prefix (List.prefix_of_prefix_length_le sub anchor (Nat.le_of_lt early)) early pub).elim
  · have begin_ := List.prefix_of_prefix_length_le anchor sub (Nat.le_of_not_gt early)
    obtain ⟨z,inside⟩ := checkpointInteriorPrefix path begin_ sub
    obtain ⟨rip,id⟩ := classify inside pub
    have arg := checkpointWrapperArgument inside ag run only id.history
    rw [←inside.physical.2] at arg
    have addr : pc = 0x40639d := at_.rip.symm.trans rip
    simp only [publicRequest,addr,ite_true,Option.some.injEq] at req
    exact ⟨req.symm.trans ((congrArg BitVec.toNat arg).trans size),le,Nat.lt_succ_self _⟩

end ProvableZdr.Llama2c.ReadCheckpoint
