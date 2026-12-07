import ProvableZdr.Llama2c.RunState.Machine.InnerSite
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.RunState.Machine.FirstMalloc

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

theorem InnerRun.sites {l f row root aliases entry start c args target now x}
    (body : InnerRun l f row root aliases entry start c args target)
    (path : AllocatorInterior l instrs entry start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) now x) :
    SiteFacts l now := by
  have all_ : MallocReach.certificate.InteriorPC l entry start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) := MallocReach.interiorPC replyRule l entry start _ c args _ body.native.pre body.native.entered
    body.agrees body.native.running body.only body.floor body.facts.socketAbsent body.facts.zombies
  rcases MallocReach.classify all_ path with ⟨t,run,fn,pc⟩|plain
  · have place : AtPC l (atPrefix l now) 0x40639d :=
      ⟨⟨now,path.physical.1,rfl⟩,path.physical.2 ▸ run.current,path.physical.2 ▸ run.user,pc⟩
    exact (mallocAliasAccount f body.native.pre body.native.entered body.agrees body.native.running body.only
      body.floor body.facts.socketAbsent body.facts.zombies body.size body.account body.every path place body.limit).2.2
  · exact MallocReach.ordinarySites plain

theorem TailLedger.sites {l f row root aliases now x}
    (h : TailLedger l f row root aliases now x)
    (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack) (ag : Agrees instrs.lifting x) :
    SiteFacts l now := by
  have inside := (h.ledger.live root (List.mem_append_right _ (List.mem_singleton_self _))).inside
  exact MallocReach.ordinarySites (AfterMalloc.ordinary h.tail ag (loc inside).1 inside.physical.2)

theorem FrontPhase.sites {l f row root now x target n t args k H}
    (h : FrontPhase l f row root target now x (n+1))
    (walk : Walked l root.key.entry root.start root.stack) (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting root.start) (run : Running root.start l.tid t) (only : OnlyTask root.start.machine l.tid)
    (en : Thread.enterFn image "calloc" args k root.stack=some t) (pc : root.start.machine.RIP=0x406040)
    (account : HeapAt l root.key.entry H) (every : EveryReceipt l root.key.entry (allowanceBefore f))
    (count : (reg (atPrefix l root.key.entry) .rdi).toNat=f.elements)
    (width : (reg (atPrefix l root.key.entry) .rsi).toNat=f.width) (limit : CurrentDataLimit (atPrefix l root.key.entry).external) :
    SiteFacts l now := by
  obtain ⟨_,⟨u,k,runs,steps⟩⟩ := h.cursor
  cases steps with
  | next fn _ _ _ =>
    have rule : CallocReach.pcOK u.fn (atPrefix l now).RIP=true := (loc h.inside).2 runs
    simp only [CallocReach.pcOK,ite_eq_left fn,Bool.or_eq_true,beq_iff_eq] at rule
    rcases rule with atPC | plain
    · have span {p z} (path : AllocatorInterior l instrs root.key.entry root.start root.stack p z) : root.key.entry<+:p := by
        induction path with
        | entryState => exact List.prefix_refl _
        | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
      obtain ⟨turns,rfl⟩ := span h.inside
      have place : AtPC l (atPrefix l (root.key.entry++turns)) 0x406040 := ⟨⟨_,h.inside.physical.1,rfl⟩,h.inside.physical.2 ▸ runs.current,h.inside.physical.2 ▸ runs.user,atPC⟩
      have stamp := (EntryEdges.callocIdentity walk loc ag run only en h.inside atPC).1
      exact (callocIdleSite f walk loc ag run only en pc account every count width h.inside place
        (limit.of_currentProcess (openResourcesAfterExpiries stamp.timers).1)).2
    · exact MallocReach.ordinarySites plain

end ProvableZdr.Llama2c.RunState.Machine
