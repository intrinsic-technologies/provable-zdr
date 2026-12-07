import ProvableZdr.Llama2c.RunState.Machine.EntryIdentity
import ProvableZdr.Llama2c.RunState.Machine.IdleReceipts
import ProvableZdr.Llama2c.RunState.Machine.Allowance
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs
open Mallocng ScratchDepth.Interior Llama2c.Main

private theorem insideAt {l entry now start x stack p} (whole : AllocatorInterior l Img.instrs entry start stack now x)
    (lower : entry <+: p) (upper : p <+: now) : ∃ z, AllocatorInterior l Img.instrs entry start stack p z := by
  induction whole with
  | entryState exhausted reached => obtain rfl := lower.eq_of_length_le upper.length_le;exact ⟨_,.entryState exhausted reached⟩
  | @step last a b d prev before go ih =>
    by_cases bound : p.length≤last.length
    · exact ih (List.prefix_of_prefix_length_le upper (List.prefix_append last [d]) bound)
    have done_ := upper.eq_of_length_le (by simp only [List.length_append,List.length_singleton];omega)
    exact done_ ▸ ⟨_,prev.step before go⟩

/-- Repeated visits to an actual calloc carry the original heap, its alternate
    receipt histories, and exactly this field's register product. -/
theorem callocIdleSite {l entry turns start x stack t args k H}
    (f : Field) (walk : Walked l entry start stack) (loc : CallocReach.certificate.InteriorPC l entry start stack)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (en : Thread.enterFn Img.image "calloc" args k stack=some t)
    (initial : start.machine.RIP=0x406040) (slot : HeapAt l entry H)
    (prior : EveryReceipt l entry (allowanceBefore f))
    (count : (reg (atPrefix l entry) .rdi).toNat=f.elements) (width : (reg (atPrefix l entry) .rsi).toNat=f.width)
    (inside : AllocatorInterior l Img.instrs entry start stack (entry++turns) x)
    (active : AtPC l (atPrefix l (entry++turns)) 0x406040)
    (data : CurrentDataLimit (atPrefix l (entry++turns)).external) :
    HeapAt l (entry++turns) H ∧ SiteFacts l (entry++turns) := by
  obtain ⟨stamp,regs⟩ := EntryEdges.callocIdentity walk loc ag run only en inside active.rip
  have gap : NoReturn l entry turns := by
    apply noReturnAtIdle
    intro p low high
    obtain ⟨z,prefix_⟩ := insideAt inside low high
    obtain ⟨ending,eqn⟩ := high
    have earlier (d) (hd : d∈p.drop entry.length) : ScheduleOrExpiry d := by
      apply stamp.history
      rw [←eqn,List.drop_append_of_le_length low.length_le]
      exact List.mem_append_left _ hd
    have address := (wrapperBeforeRun prefix_ ag run only earlier).1
    have here : (atPrefix l p).RIP=0x406040 := prefix_.physical.2 ▸ address.trans initial
    have reached := EntryEdges.callocIdentity walk loc ag run only en prefix_ here
    obtain ⟨_,_,_,_,states⟩ := walk
    have atStart : (atPrefix l entry).RIP=0x406040 := by rw [(states prefix_).2,initial]
    exact ⟨reached.2 .rsp,here.trans atStart.symm⟩
  have heapTimes {a b J} (times : TimersExpired a b) (old : HeapInv (heapEnv l) a J) : HeapInv (heapEnv l) b J := by
    induction times with
    | refl => exact old
    | expire _ _ _ _ _ ih => exact ih (CallLegs.heapAfterExpiry old _ _ _ _)
  have account := BuildTokenizerSampler.heapOnMain slot gap (heapTimes stamp.timers slot.inv)
  exact ⟨account,fieldSiteFacts f active ((congrArg BitVec.toNat (regs .rdi)).trans count) ((congrArg BitVec.toNat (regs .rsi)).trans width) account
    (prior.travel gap) data⟩

end ProvableZdr.Llama2c.RunState.Machine
