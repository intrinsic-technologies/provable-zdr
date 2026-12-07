import ProvableZdr.Llama2c.MapWeights.InteriorSites

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img
open Llama2c.MapWeights

/-- A public malloc wrapper, possibly revisited through schedules and timer
    expiries, still has its entry heap. Its room bound applies to every
    recorded heap at this decision prefix. -/
private theorem wrapperSite {l entry turns H pages n}
    (heap : HeapAt l entry H) (initial : PageAllowance l entry pages)
    (gap : NoReturn l entry turns) (wrap : WrapperEntry l entry (entry ++ turns))
    (pc : (atPrefix l (entry ++ turns)).RIP = 0x40639d)
    (size : (reg (atPrefix l (entry ++ turns)) .rdi).toNat = n)
    (imageBound : (firstHeap l).dataBase ≤ 3)
    (fits : 3 + pages + needPages n ≤ 5368709120/4096)
    (limit : CurrentDataLimit (atPrefix l entry).external) : SiteFacts l (entry ++ turns) := by
  have after {k k' : KernelData} (times : TimersExpired k k')
      (inv : HeapInv (heapEnv l) k H) (lim : CurrentDataLimit k) :
      HeapInv (heapEnv l) k' H ∧ CurrentDataLimit k' := by
    induction times with
    | refl => exact ⟨inv,lim⟩
    | expire _ _ _ _ _ ih => exact ih inv.expired lim
  obtain ⟨inv,lim⟩ := after wrap.timers heap.inv limit
  constructor
  · intro addr loc _
    dsimp only
    intro _
    obtain rfl := loc.rip.symm.trans pc
    obtain ⟨ns,k,hist⟩ := heap.history
    refine ⟨⟨H,inv,heap.base,ns,k,hist.travel turns gap⟩,?_⟩
    intro J recorded
    refine ⟨recorded.inv.2.2.budget,?_⟩
    intro proc lims selected limits
    obtain ⟨ns,k,paid⟩ := recorded.history
    have counted := initial.travel gap J ns k paid
    have base : J.dataBase ≤ 3 := recorded.base ▸ imageBound
    have soft := lim.soft selected limits
    change 5368709120 ≤ lims.soft.toNat at soft
    change J.dataBase + J.dataPages + needPages (if (0x40639d : BitVec 64) = 0x406040 then _ else _) ≤ lims.soft.toNat / 4096
    rw [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040),size]
    omega
  · intro atExit
    exact absurd (pc.symm.trans atExit.rip) (by decide : (0x40639d : BitVec 64) ≠ 0x401040)

/-- Site coverage for one tokenizer table allocation, including every
    scheduler alias of the public entry before its physical first RET. -/
theorem tableMallocInteriorSites {l entry start outer now x n H pages} {c : HeapCall} {args t}
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start outer now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (size : (reg start.machine .rdi).toNat = n)
    (closed : heapCallsClosed l entry) (heap : HeapAt l entry H) (initial : PageAllowance l entry pages)
    (imageBound : (firstHeap l).dataBase ≤ 3) (fits : 3 + pages + needPages n ≤ 5368709120/4096)
    (limit : CurrentDataLimit (atPrefix l entry).external) : SiteFacts l now := by
  have reach : MallocReach.certificate.InteriorPC l entry start outer := MallocReach.interiorPC replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have repeated : WrapperIdentity 0x40639d l entry start outer := MallocReach.wrapperIdentity replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have bound : AllocatorStackBound l instrs entry start outer := malloc_stackBound replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have span : entry <+: now := by
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  rcases MallocReach.classify reach path with ⟨_,_,_,pc⟩ | ordinary
  · have wrap := repeated path pc
    have arg := ReadCheckpoint.checkpointWrapperArgument path ag run only wrap.history
    rw [←path.physical.2] at arg
    obtain ⟨turns,rfl⟩ := span
    apply wrapperSite heap initial _ wrap pc ((congrArg BitVec.toNat arg).trans size) imageBound fits limit
    apply mapperInteriorGap path closed bound room
    intro p z inside pub
    rcases MallocReach.classify reach inside with ⟨_,_,_,at_⟩ | off
    · exact (repeated inside at_).rsp
    · exact (MallocReach.noPublic off pub).elim
  · exact MallocReach.ordinarySites ordinary

end ProvableZdr.Llama2c.BuildTokenizer.Machine
