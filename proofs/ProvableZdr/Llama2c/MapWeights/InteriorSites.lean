import ProvableZdr.Llama2c.MapWeights.PhysicalPop

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img

/-- Before the matching RET, a mapper malloc cannot complete another receipt.
    Earlier invocations may already have paid into the same history. -/
theorem mapperInteriorGap {l entry start stack turns x}
    (path : AllocatorInterior l instrs entry start stack (entry ++ turns) x)
    (closed : heapCallsClosed l entry) (bound : AllocatorStackBound l instrs entry start stack)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (alias : ∀ {p z}, AllocatorInterior l instrs entry start stack p z → publicAt l p →
      reg (atPrefix l p) .rsp = reg (atPrefix l entry) .rsp) : NoReturn l entry turns := by
  apply noReturnOfMain closed
  intro a b lo ab hi _ pub popped
  obtain ⟨_,atA⟩ := ReadCheckpoint.checkpointInteriorPrefix path lo (ab.trans hi)
  obtain ⟨_,atB⟩ := ReadCheckpoint.checkpointInteriorPrefix path (lo.trans ab) hi
  have ceiling := bound atB
  rw [popped,alias atA pub,BitVec.toNat_add,Nat.mod_eq_of_lt (by simpa using room)] at ceiling
  simp at ceiling
  omega

private theorem invTimers {k k' H E} (times : TimersExpired k k') (inv : HeapInv E k H) :
    HeapInv E k' H := by
  induction times with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

private theorem limitTimers {k k'} (times : TimersExpired k k') (limit : CurrentDataLimit k) :
    CurrentDataLimit k' := by
  induction times with
  | refl => exact limit
  | expire _ _ _ _ _ ih => exact ih limit

theorem mapperWrapperSite {l ds entry turns ns n remaining H}
    (heap : HeapAt l entry H) (prior : MapperPops l ds entry ns)
    (initial : PageAllowance l ds (Budget.need 1264))
    (order : ns ++ n :: remaining = Concrete.weights)
    (gap : NoReturn l entry turns) (wrap : WrapperEntry l entry (entry ++ turns))
    (pc : (atPrefix l (entry ++ turns)).RIP = 0x40639d)
    (size : (reg (atPrefix l (entry ++ turns)) .rdi).toNat = n)
    (imageBound : (firstHeap l).dataBase ≤ 3) (limit : CurrentDataLimit (atPrefix l entry).external) :
    SiteFacts l (entry ++ turns) := by
  obtain ⟨_,_,history⟩ := heap.history
  have here : HeapAt l (entry ++ turns) H :=
    ⟨invTimers wrap.timers heap.inv,heap.base,_,_,history.travel turns gap⟩
  constructor
  · intro addr loc _
    dsimp only
    intro _
    have eq := loc.rip.symm.trans pc
    subst addr
    refine ⟨⟨_,here⟩,?_⟩
    intro J recorded
    refine ⟨recorded.inv.2.2.budget,?_⟩
    intro proc lim selected limits
    have soft := (limitTimers wrap.timers limit).soft selected limits
    change 5368709120 ≤ lim.soft.toNat at soft
    obtain ⟨_,_,hj⟩ := recorded.history
    have pages := ((prior.travel turns gap).allowance initial) _ _ _ hj
    have base : J.dataBase ≤ 3 := recorded.base ▸ imageBound
    have total := congrArg (fun xs : List Nat => (xs.map Budget.need).sum) order
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
    have member : n ∈ Concrete.weights := order ▸ List.mem_append_right ns List.mem_cons_self
    have eqNeed : needPages n = Budget.need n := by
      simp only [Concrete.weights,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have reserve : 3 + Budget.need 1264 + (Concrete.weights.map Budget.need).sum ≤ 5368709120/4096 := by decide
    change J.dataBase + J.dataPages + needPages (if (0x40639d : BitVec 64) = 0x406040 then _ else _) ≤ lim.soft.toNat / 4096
    rw [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040),size,eqNeed]
    omega
  · intro atExit
    exact absurd (pc.symm.trans atExit.rip) (by decide : (0x40639d : BitVec 64) ≠ 0x401040)

/-- Every interior prefix of the reached mapper malloc satisfies the global
    heap and exit site obligations, including all aliases of the public entry. -/
theorem mapperMallocInteriorSites {l ds entry start outer now x ns n H remaining} {c : HeapCall} {args t}
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start outer now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (size : (reg start.machine .rdi).toNat = n)
    (prior : MapperPops l ds entry ns) (closed : heapCallsClosed l entry)
    (heap : HeapAt l entry H) (initial : PageAllowance l ds (Budget.need 1264))
    (order : ns ++ n :: remaining = Concrete.weights)
    (imageBound : (firstHeap l).dataBase ≤ 3) (limit : CurrentDataLimit (atPrefix l entry).external) :
    SiteFacts l now := by
  have reach : MallocReach.certificate.InteriorPC l entry start outer := MallocReach.interiorPC replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have repeated : WrapperIdentity 0x40639d l entry start outer := MallocReach.wrapperIdentity replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have bound : AllocatorStackBound l instrs entry start outer := malloc_stackBound replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have span : entry <+: now := by
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  rcases MallocReach.classify reach path with ⟨_,_,_,pc⟩ | off
  · have wrap := repeated path pc
    have arg := ReadCheckpoint.checkpointWrapperArgument path ag run only wrap.history
    rw [←path.physical.2] at arg
    obtain ⟨turns,rfl⟩ := span
    apply mapperWrapperSite heap prior initial order _ wrap pc ((congrArg BitVec.toNat arg).trans size) imageBound limit
    apply mapperInteriorGap path closed bound room
    intro p z inside pub
    rcases MallocReach.classify reach inside with ⟨_,_,_,at_⟩ | ordinary
    · exact (repeated inside at_).rsp
    · exact (MallocReach.noPublic ordinary pub).elim
  · exact MallocReach.ordinarySites off

end ProvableZdr.Llama2c.MapWeights
