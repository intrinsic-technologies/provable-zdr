import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerReturnSlot
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerReturnWords
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerStreams
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerLog
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
set_option maxRecDepth 16000
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng

theorem samplerGuardedRet {l H s o rs} (slot : SamplerSlot l H s) (entry : At l .sampler s)
    (post : (mallocSpec (HeapReply (some l.tid))).post (samplerMappedCall l H s) o rs) :
    Thread.ret Img.image samplerStack o=.next (LegPlans.Site.sampler.back o []) := by
  obtain ⟨_,_,hp,_,_⟩ := post
  have word : (samplerMappedCall l H s).call.ret=LegPlans.Site.sampler.pc := by
    change memLoad s.external (heapCallAt l H s).call.rsp 64=0x401240
    rw [heapCallAt_rsp]
    exact samplerReturnAddress slot entry
  exact LegPlans.Site.ret (hp.returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) word))

/-- The source and the native post suffice for the physical RET successor.
The RET step keeps all page tables. The native post and the two preceding
safety facts identify the successor's file bytes with the source's bytes. -/
theorem samplerRetFrames {l ds H x y u out rs}
    (entry : At l .sampler (atPrefix l ds))
    (source : AtThread l.tid x u) (target : AtThread l.tid y (LegPlans.Site.sampler.back out []))
    (step : u.step Img.image=.next (LegPlans.Site.sampler.back out []))
    (post : (mallocSpec (HeapReply (some l.tid))).post (samplerMappedCall l H (atPrefix l ds)) out rs)
    (safe : Safe l.initial x.machine l.tid l.ports) (pipes : PipeFrame l x.machine) :
    Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine := by
  have backing := thread_step_store step
  rw [source.relation.store,target.relation.store] at backing
  have returned : out.store=y.machine.external := target.relation.store
  obtain ⟨_,_,hp,_,_⟩ := post
  have files : LinuxUserPrelude.FileSystemUnchanged (atPrefix l ds) y.machine := by
    change y.machine.external.fileSystem=_ ∧ _
    rw [←returned]
    exact hp.frame.files
  refine ⟨safeBacking safe backing ?_,pipeFrameBacking pipes backing⟩
  intro page mem off bound
  have launch : page∈l.initial.external.fileSystem.pages := safe.files.1 ▸ mem
  have original : page∈(atPrefix l ds).external.fileSystem.pages := by
    rw [entry.2.2.files.1]
    exact launch
  exact (files.2 page original off bound).trans
    ((entry.2.2.files.2 page launch off bound).trans (safe.files.2 page launch off bound).symm)

/-- Rebuild the sampler-back cut at the first physical RET, using the
receipt and heap post for this decision prefix. Schedules can have produced
several entries with the same guard, all covered by the ledger. -/
theorem samplerReturn {l H ds finish o rs y}
    (cut : CutState l .sampler ds H) (entry : At l .sampler (atPrefix l ds))
    (normal : (Ladder.trace P l.initial finish).ending=.exhausted) (state : atPrefix l finish=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (LegPlans.Site.sampler.back o []))
    (regs : RegsAt mainReturnMask o.values y.machine)
    (post : (mallocSpec (HeapReply (some l.tid))).post (samplerMappedCall l H (atPrefix l ds)) o rs)
    (safe : Safe l.initial y.machine l.tid l.ports) (pipes : PipeFrame l y.machine)
    (pay : AtPC l (atPrefix l finish) 0x401240 → poppedAt l ds finish →
      ReturnedCall l ds finish (some 256000) ∧ WalkReceipts l finish ds finish ∧
      ReceiptPagesAt l finish afterSamplerPages) :
    ∃ J, RowReturn l .sampler (atPrefix l ds) ds finish J := by
  let s := atPrefix l ds
  have slot : SamplerSlot l H s := cut.extra.1
  have back := (show AtThread l.tid y (LegPlans.Site.sampler.back o []) from ⟨ag,run⟩).relation
  have ⟨rip,sp,ax⟩ := samplerBackRegisters back
  have pc : AtPC l (atPrefix l finish) 0x401240 := ⟨⟨finish,normal,rfl⟩,
    state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  have store : o.store=(atPrefix l finish).external := state ▸ back.store
  have popped : reg (atPrefix l finish) .rsp=reg s .rsp+8 := by
    obtain ⟨_,J,hp,_,_⟩ := post
    have stack : word o.values 4=(heapCallAt l H s).call.rsp+8 := hp.returns.2.1
    rw [state,sp,stack,heapCallAt_rsp]
  have pop : poppedAt l ds finish :=
    ⟨popped,pc.rip.trans (samplerReturnAddress slot entry).symm⟩
  obtain ⟨receipt,log,census⟩ := pay pc pop
  obtain ⟨J,hp,extra⟩ := samplerReturnedSlot entry slot post store (state ▸ regs) (log.closed cut.closed)
  have physical := (samplerMappedPost hp).1
  have n : (word (samplerMappedCall l H s).call.args 7).toNat=256000 := by
    change (word (heapCallAt l H s).call.args 7).toNat=256000
    rw [heapCallAt_rdi,show reg s .rdi=256000 from entry.2.1.2]; decide
  have paid : Budget.CallCharge (some 256000) (word o.values 0) H J := n ▸ hp.charge
  have result : reg (atPrefix l finish) .rax=word o.values 0 := state ▸ ax
  obtain ⟨registered,schedule⟩ := samplerPaid cut.heap cut.budget receipt (store ▸ hp.inv) hp.dataBase (result ▸ paid)
  have streams := samplerStreamsAfter slot cut.files physical store (state ▸ pipes) extra.1.pristine
  have kernel := Cleanup.kernelAfterHeap cut.kernel entry.1.current cut.heap.inv.1 rfl rfl store.symm hp
  obtain ⟨words,tid⟩ := samplerExitAfter cut physical
  obtain ⟨tables,_,vocab⟩ := extra.1.words
  refine ⟨J,⟨⟨pc,trivial,state ▸ safe⟩,pop.1,streams.budget,registered,log,schedule,streams,kernel,
    state ▸ Reentry.ofRunning Img.instrs rfl ag run .samplerBack rip,samplerSavedAfter slot cut.saved receipt physical store,
    store ▸ words,store ▸ tid,fun cold => (Llama2c.Calls.initOfAlloc (store ▸ hp.inv) vocab.table cold).elim,extra,census⟩⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
