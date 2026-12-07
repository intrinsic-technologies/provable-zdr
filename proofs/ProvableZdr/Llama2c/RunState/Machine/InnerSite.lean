import ProvableZdr.Llama2c.RunState.Machine.FrontPhase
import ProvableZdr.Llama2c.RunState.Machine.FrontEntry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler

/-- The accepted schedule and expiry decisions at the exported jump cannot
    complete any earlier invocation. Every repeated visit inherits the original account. -/
theorem mallocAliasAccount {l ds start stack c args t H now x} (f : Field)
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (en : Thread.enterFn image "malloc" args start.machine.external stack=some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100≤(reg start.machine .rsp).toNat) (sockets : ∀ id,start.machine.external.socket? id=none)
    (zombies : NoExternalZombie start.machine.external) (bytes : (word args 7).toNat=f.bytes)
    (initial : HeapAt l ds H) (budget : EveryReceipt l ds (allowanceBefore f))
    (inside : AllocatorInterior l instrs ds start stack now x) (site : AtPC l (atPrefix l now) 0x40639d)
    (data : CurrentDataLimit (atPrefix l ds).external) :
    HeapAt l now H ∧ EveryReceipt l now (allowanceBefore f) ∧ SiteFacts l now := by
  have identity : WrapperIdentity 0x40639d l ds start stack :=
    malloc_wrapperIdentity MallocReach.afterWrapper (by decide) MallocReach.afterOutside replyRule
      l ds start stack c args t pre en ag run only floor sockets zombies
  have initialPC := (mallocEntryRegisters en ag run).2.2
  have source {p z} (h : AllocatorInterior l instrs ds start stack p z) : atPrefix l ds=start.machine := by
    induction h with
    | entryState _ eqn => exact eqn
    | step _ _ _ ih => exact ih
  have span : ds <+: now := by
    clear site data
    induction inside with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  obtain ⟨turns,rfl⟩ := span
  have stamp := identity inside site.rip
  have gap : NoReturn l ds turns := by
    apply noReturnAtIdle
    intro p low high
    obtain ⟨z,path⟩ := allocatorPrefixAt inside low high
    obtain ⟨last,eqn⟩ := high
    have prior (d) (hd : d∈p.drop ds.length) : ScheduleOrExpiry d := by
      apply stamp.history
      rw [←eqn,List.drop_append_of_le_length low.length_le]
      exact List.mem_append_left _ hd
    have pc : (atPrefix l p).RIP=0x40639d :=
      path.physical.2 ▸ (wrapperBeforeRun path ag run only prior).1.trans initialPC
    have begin_ : atPrefix l ds=start.machine := source path
    exact ⟨(identity path pc).rsp,pc.trans (begin_ ▸ initialPC.symm)⟩
  have heapAfter {a b} (history : TimersExpired a b) (old : HeapInv (heapEnv l) a H) : HeapInv (heapEnv l) b H := by
    induction history with
    | refl => exact old
    | expire _ _ _ _ _ ih => exact ih (heapAfterExpiry old _ _ _ _)
  have account := heapOnMain initial gap (heapAfter stamp.timers initial.inv)
  have fresh := budget.travel gap
  obtain ⟨_,sites⟩ := nestedAliasKinds f c stack pre en ag run only floor sockets zombies bytes
  rcases sites inside with away|⟨_,_,size⟩
  · exact (away ⟨0x40639d,_,site,rfl⟩).elim
  · change some (some (reg (atPrefix l (ds++turns)) .rdi).toNat)=some (some f.bytes) at size
    have count : (reg (atPrefix l (ds++turns)) .rdi).toNat=f.elements*f.width := Option.some.inj (Option.some.inj size)
    exact ⟨account,fresh,innerMallocSiteFacts f site count account fresh (data.of_currentProcess (openResourcesAfterExpiries stamp.timers).1)⟩

end ProvableZdr.Llama2c.RunState.Machine
