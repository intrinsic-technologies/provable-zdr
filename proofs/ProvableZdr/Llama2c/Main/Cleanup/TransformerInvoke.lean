import ProvableZdr.Llama2c.Main.Cleanup.InnerFree
import ProvableZdr.Llama2c.Main.Cleanup.FreeTicket
import ProvableZdr.Llama2c.Main.Cleanup.FreeContinuation
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.FreeWrites
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 12000

def IsDestructor : Site → Prop
  | .freeSampler | .freeTokenizer | .freeTransformer => True
  | _ => False

/-- One physical destructor free. The previous interval may itself contain
    many frees. Its receipts are extended to this RET before concatenation. -/
structure ReleaseArrival (l : Launch) (outer : Site) (row entry : List Decision) (x : State Img.image)
    (c : HeapCall) (H : HeapState) (caller : BitVec 64) : Prop where
  destructor : IsDestructor outer
  exhausted : (Ladder.trace P l.initial entry).ending=.exhausted
  state : atPrefix l entry=x.machine
  heap : HeapAt l entry H
  receipts : WalkReceipts l entry row entry
  budget : BudgetAt l outer.entry H
  physical : Calls.AllocatorReplies.PhysicalFacts l x.machine
  armed : armedCount x.machine.external≤armedCount l.initial.external
  pc : FreeEntryAt l caller entry entry
  env : c.E=heapEnv l
  initial : c.H=H
  rsp : c.call.rsp=reg (atPrefix l entry) .rsp
  store : c.call.mem=(atPrefix l entry).external
  word_ : c.call.ret=caller
  floor : 0x401100≤(reg x.machine .rsp).toNat
  sockets : ∀ id, x.machine.external.socket? id=none
  zombies : NoExternalZombie x.machine.external
  below : (reg (atPrefix l entry) .rsp).toNat≤(reg (atPrefix l row) .rsp).toNat
  high : (reg (atPrefix l row) .rsp).toNat+8<2^64

private theorem releaseBudget {l outer from_ to_ H J} (release : IsDestructor outer)
    (paid : Released l from_ to_ H J) (budget : BudgetAt l outer.entry H) : BudgetAt l outer.entry J := by
  cases outer <;> first | exact (paid.budget budget) | contradiction

private theorem beforeOuter {l outer row entry start stack now x}
    (depth : AllocatorStackBound l Img.instrs entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (below : (reg (atPrefix l entry) .rsp).toNat≤(reg (atPrefix l row) .rsp).toNat)
    (high : (reg (atPrefix l row) .rsp).toNat+8<2^64) :
    ¬RowStop l outer (atPrefix l row) x.machine := by
  intro done_
  have h := congrArg BitVec.toNat done_.2
  rw [←inside.physical.2,BitVec.toNat_add,Nat.mod_eq_of_lt (by exact high)] at h
  change (reg (atPrefix l now) .rsp).toNat=(reg (atPrefix l row) .rsp).toNat+8 at h
  have := depth inside; omega

private theorem afterRet {l s x y t v o stack} {c : HeapCall} {J}
    (entry : Safe l.initial s l.tid l.ports) (atFree : c.call.mem=s.external)
    (before : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (ret : ReturnThread Img.image stack o t) (pop : Thread.ret Img.image stack o=.next v)
    (ag' : Agrees Img.instrs.lifting y) (run' : Running y l.tid v)
    (memory : y.machine.external=o.store) (hp : HeapPost c o J freeScratch none) :
    Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine := by
  have same := thread_step_store (ret.step.trans pop)
  rw [(ScratchDepth.Interior.running_relation ag run).store,(ScratchDepth.Interior.running_relation ag' run').store] at same
  have files : FileSystemUnchanged s y.machine := by
    change y.machine.external.fileSystem=s.external.fileSystem ∧ _
    rw [memory,←atFree]; exact hp.frame.files
  refine ⟨BuildTokenizerSampler.safeBacking before.safe same ?_,BuildTokenizerSampler.pipeFrameBacking before.pipe same⟩
  intro p member off bound
  have initial := before.safe.files.1 ▸ member
  exact (files.2 _ (entry.files.1 ▸ initial) _ bound).trans
    ((entry.files.2 _ initial _ bound).trans (before.safe.files.2 _ initial _ bound).symm)

/-- Enter a mandatory or classifier free. There is no row-wide caller-frame
    premise. The continuation receives the extended physical receipt walk,
    R35 budget, surviving allocation bytes, and the exact native output. -/
theorem prependFree (site : InnerFreeReturn) {l outer row entry x c H t rule n reserve}
    (a : ReleaseArrival l outer row entry x c H site.pc)
    (pre : (freeSpec rule).pre c c.call.args x.machine.external)
    (enters : Thread.enterFn Img.image "free" c.call.args x.machine.external site.frames=some t)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (body : CallsSegment Img.instrs.lifting l.tid ReplyHistory (NativeEnd l Img.instrs (freeSpec rule) c site.frames) n [] t)
    (next : ∀ {q i y} {o : CFG.Output Value KernelData Reg.count} {rs J}, let finish := q++[.run i]
      NativeReplies l entry q rs → o.store=(atPrefix l finish).external →
      (Ladder.trace P l.initial finish).ending=.exhausted → atPrefix l finish=y.machine →
      Agrees Img.instrs.lifting y → Running y l.tid (site.returned o) → OnlyTask y.machine l.tid →
      Safe l.initial y.machine l.tid l.ports → PipeFrame l y.machine →
      HeapAt l finish J → WalkReceipts l finish row finish → BudgetAt l outer.entry J →
      HeapTrace c.call.mem.current rule rs → HeapPost c o J freeScratch none →
      J.allocs=H.allocs.filter (·.1 != word c.call.args 7) → BytesKept c.call.mem o.store J.allocs →
      RowSuffix l outer (atPrefix l row) reserve finish y) :
    RowSuffix l outer (atPrefix l row) (reserve+(n+1+armedCount l.initial.external)) entry x := by
  let fs := site.frames
  have obs := ScratchDepth.Interior.free_observedInteriorFacts rule l entry x fs c _ t pre enters ag run only a.floor a.sockets a.zombies
  have walked := freeWalked rule l entry x fs c _ t pre enters ag run only a.floor a.sockets a.zombies
  have pcs : ScratchDepth.Interior.FreeInteriorPC l entry x fs := ScratchDepth.Interior.free_interiorPC rule l entry x fs c _ t pre enters ag run only a.floor a.sockets a.zombies
  have wrappers : ScratchDepth.Interior.WrapperIdentity 0x406127 l entry x fs := ScratchDepth.Interior.free_wrapperIdentity rule l entry x fs c _ t pre enters ag run only a.floor a.sockets a.zombies
  have ranked := ScratchDepth.Interior.free_rankedReturn rule l entry x fs c _ t pre enters ag run only a.floor a.sockets a.zombies
  have active {now z} (inside : AllocatorInterior l Img.instrs entry x fs now z) :=
    Calls.AllocatorReplies.interiorFacts BuildTokenizerSampler.WriteForms.freeWrites walked (fun h => (pcs h).1) a.physical inside
  let sectionEnd : FreeSectionEnd l (freeSpec rule) c entry x fs (RowSuffix l outer (atPrefix l row) reserve) := by
    refine ⟨fun h => ⟨(active h).safe,(active h).pipe⟩,?_⟩
    intro q z rs u o inside log agree running ret post
    obtain ⟨_,J,hp,_,_⟩ := id post
    have pop := site.pops a.word_ hp
    refine ⟨_,pop,?_⟩
    intro i y go backAg back only'
    have physical := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
    have reached : atPrefix l (q++[.run i])=y.machine := physical.2
    have mem : y.machine.external=o.store :=
      (ScratchDepth.Interior.running_relation backAg back).store.symm.trans (LinuxUserProofs.VM.ret_store pop)
    have stored := mem.symm.trans (congrArg (fun z : KernelState => z.external) physical.2).symm
    have room : (reg (atPrefix l entry) .rsp).toNat+8<2^64 := by have := a.below; have := a.high; omega
    have ticket := FreeLog.atReturn a.pc obs.stackBound room
      (FreeEntryAt.ofWrapper a.pc (FreePCExclusion.ofInterior pcs) wrappers) inside running ret go
    obtain ⟨sp,rip⟩ := site.registers backAg back
    have pc : AtPC l (atPrefix l (q++[.run i])) site.pc :=
      ⟨⟨_,physical.1,rfl⟩,reached ▸ back.current,reached ▸ back.user,reached ▸ rip⟩
    have wordAt : site.pc=memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 := by
      rw [←a.store,←a.rsp]; exact a.word_.symm
    obtain ⟨done_,K,paid,heap,hp',removed,kept⟩ := sealFreeInvocation ticket pc
      ⟨reached ▸ (sp.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) a.rsp))),pc.rip.trans wordAt⟩
      a.heap a.env a.initial stored post
    have all := (a.receipts.extendFinish done_.receipts.prefix).append done_.receipts
    obtain ⟨safe,pipe⟩ := afterRet a.physical.safe (a.store.trans (congrArg (fun z : KernelState => z.external) a.state))
      (active inside) agree running ret pop backAg back mem hp'
    exact next log stored physical.1 physical.2 backAg back only' safe pipe heap all (releaseBudget a.destructor paid a.budget) post.1 hp' removed kept
  obtain ⟨_,progress,_,init⟩ := body
  apply sectionEnd.prepend (Pipe.device l) walked obs.observed ranked (fun _ _ h => h.elim)
    (fun h => FreePCExclusion.sites (FreePCExclusion.ofInterior pcs) h)
    (fun h => beforeOuter obs.stackBound h a.below a.high) a.exhausted a.state
    (.running ag run only (progress.callSteps n [] t init))
  exact Nat.add_le_add_left a.armed (n+1)

end ProvableZdr.Llama2c.Main.Cleanup
