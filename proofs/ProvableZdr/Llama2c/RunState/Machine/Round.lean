import ProvableZdr.Llama2c.RunState.Machine.OuterRet
import ProvableZdr.Llama2c.RunState.Machine.OuterWindow
import ProvableZdr.Llama2c.RunState.Machine.OuterEntry
import ProvableZdr.Llama2c.RunState.Machine.PhaseSites

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

/-- Admission shared by the three phases of one physical run-state field. -/
structure Round (l : Launch) (f : Field) (row : List Decision) (H : HeapState)
    (root : HeapInvocation) (outer : Frames) (c : HeapCall) (args : Regs) (target : Thread KernelData) : Prop where
  cut : CutState l .state row H
  native : (callocSpec replyRule).pre c c.call.args c.call.mem
  walk : Walked l root.key.entry root.start root.stack
  locations : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack
  agrees : Agrees instrs.lifting root.start
  only : OnlyTask root.start.machine l.tid
  running : Running root.start l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem root.stack)
  live : root.Live l root.key.entry root.start
  bytes : Calloc.count c.call=f.bytes
  request : root.key.request=some f.bytes
  stack : root.stack=f.frames outer
  entryRsp : c.call.rsp=(callAt (atPrefix l row)).rsp-128
  entryPC : (atPrefix l root.key.entry).RIP=0x406040
  account : HeapAt l root.key.entry c.H
  every : EveryReceipt l root.key.entry (allowanceBefore f)
  outside : OrdinaryTravel.OutsideHeap l root.key.entry
  env : c.E=heapEnv l
  limit : CurrentDataLimit c.call.mem
  site : Calloc.MallocSite c args
  enters : Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
    (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack)=some target

inductive RoundPhase (l : Launch) (f : Field) (row : List Decision) (root : HeapInvocation)
    (c : HeapCall) (args : Regs) (target : Thread KernelData) (now : List Decision) (x : LinuxUserProofs.VM.State image) : Prop where
  | front {n} (progress : FrontPhase l f row root target now x (n+1)) : RoundPhase l f row root c args target now x
  | malloc {aliases entry start}
      (body : InnerRun l f row root aliases entry start (atStore (Calloc.inner c args) start.machine.external) args target)
      (path : AllocatorInterior l instrs entry start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) now x) :
      RoundPhase l f row root c args target now x
  | clearing {aliases} (tail : TailLedger l f row root aliases now x) : RoundPhase l f row root c args target now x

theorem Round.keep {l f row H root outer c args target now x y d}
    (admission : Round l f row H root outer c args target) (phase : RoundPhase l f row root c args target now x)
    (inside : AllocatorInterior l instrs root.key.entry root.start root.stack now x)
    (before : ¬AllocatorRetDecision l root.stack x d) (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    RoundPhase l f row root c args target (now++[d]) y := by
  obtain ⟨_,_,_,_,states⟩ := admission.walk
  have facts := (states inside).1.environment
  cases phase with
  | @front n progress =>
    rcases progress.next admission.live admission.request admission.walk admission.locations admission.agrees admission.running
      admission.only (Calloc.enter0 ..) admission.entryPC admission.every admission.outside facts.2.2 before go with
      ⟨_,rfl,next⟩|⟨_,next⟩
    · cases n with
      | succ n => exact .front next
      | zero =>
        obtain ⟨aliases,body⟩ := enterFirstMalloc c admission.cut next admission.native admission.site admission.bytes
          admission.entryRsp admission.enters admission.live admission.walk admission.locations admission.agrees admission.only
          admission.running admission.entryPC admission.outside admission.account admission.every admission.env admission.limit
        exact .malloc body (.entryState next.inside.physical.1 next.inside.physical.2)
    · exact .front next
  | malloc body path =>
    rcases body.next path facts.1 go with next|tail
    · exact .malloc body next
    · exact .clearing tail
  | clearing tail => exact .clearing (tail.next admission.walk admission.locations before go)

/-- The actual outer RET occurs only after the nested ledger has been sealed. -/
theorem Round.atRet {l f row H root outer c args target now x d}
    (admission : Round l f row H root outer c args target) (phase : RoundPhase l f row root c args target now x)
    (ret : AllocatorRetDecision l root.stack x d) : ∃ aliases, TailLedger l f row root aliases now x := by
  cases phase with
  | front progress =>
    obtain ⟨_,_,_,_,fn⟩ := Thread.enterFn_eq_some admission.enters
    have name : target.fn="malloc" := fn ▸ rfl
    exact (progress.cursor.beforeOuterRet name f outer (admission.stack ▸ ret)).elim
  | malloc body path =>
    obtain ⟨loc,_⟩ := MallocReach.interiorPC replyRule l _ _ _ _ _ _ body.native.pre body.native.entered
      body.agrees body.native.running body.only body.floor body.facts.socketAbsent body.facts.zombies path
    exact (enclosingNotReturning (a:=root) loc rfl ret).elim
  | clearing tail => exact ⟨_,tail⟩

end ProvableZdr.Llama2c.RunState.Machine
