import ProvableZdr.Llama2c.RunState.Machine.Round

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Classify every exhausted prefix of this particular field invocation.
    The first nested RET switches to the clearing phase exactly once. -/
theorem Round.phase {l f row H root outer c args target now x}
    (a : Round l f row H root outer c args target)
    (first : RoundPhase l f row root c args target root.key.entry root.start)
    (path : AllocatorInterior l instrs root.key.entry root.start root.stack now x) :
    RoundPhase l f row root c args target now x := by
  induction path with
  | entryState => exact first
  | step prev before go ih => exact a.keep ih prev before go

theorem Round.sites {l f row H root outer c args target now x}
    (a : Round l f row H root outer c args target)
    (first : RoundPhase l f row root c args target root.key.entry root.start)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (inside : AllocatorInterior l instrs root.key.entry root.start root.stack now x) : SiteFacts l now := by
  obtain ⟨_,_,_,_,states⟩ := a.walk
  have eqn := (states inside).2
  have physical := (runningAt a.agrees a.running).1
  obtain ⟨rdi,rsi,_,pc⟩ := outerRegisters a.agrees a.running
  cases a.phase first inside with
  | front progress =>
    apply progress.sites a.walk a.locations a.agrees a.running a.only (Calloc.enter0 ..)
      pc a.account a.every
    · rw [eqn,←rdi];exact count
    · rw [eqn,←rsi];exact width
    · rw [eqn,←physical];exact a.limit
  | malloc body path => exact body.sites path
  | clearing tail => exact tail.sites a.locations (states inside).1.environment.1

/-- Construct both the native runtime and the initial physical phase from
    the entry word and registers at this exact decision prefix. -/
theorem startRound {l row H ds x} (cut : CutState l .state row H) (f : Field) (outer : Frames) (c : HeapCall)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (saved : c.call.ret=f.pc) (where_ : c.call.rsp=(callAt (atPrefix l row)).rsp-128)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem (f.frames outer)))
    (only : OnlyTask x.machine l.tid) (facts : CallFacts x.machine.external)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (state : atPrefix l ds=x.machine)
    (account : HeapAt l ds c.H) (every : EveryReceipt l ds (allowanceBefore f))
    (ledger : InvocationLedger l row ds x [] []) (env : c.E=heapEnv l) (limit : CurrentDataLimit c.call.mem) :
    let root := invocation ds x f outer
    FieldRuntime CallocReach.certificate l ds x (f.frames outer) c ∧
      ∃ args target, Round l f row H root outer c args target ∧ RoundPhase l f row root c args target ds x := by
  intro root
  obtain ⟨live,runtime⟩ := fieldTicketAtEntry cut f outer c pre count width saved where_ ag run only facts ex state
  obtain ⟨args,target,site,ent,first⟩ := startFieldFront (root:=root) c pre count width ag only run live ledger
  have bytes : Calloc.count c.call=f.bytes := by change _*_= _;rw [count,width];rfl
  have pc := (outerRegisters ag run).2.2.2
  have closed : OrdinaryTravel.OutsideHeap l ds := (ledger.log (by simp)).receipts.closed cut.closed
  exact ⟨runtime,args,target,
    ⟨cut,pre,runtime.walk,runtime.pc,ag,only,run,live,bytes,rfl,rfl,where_,state ▸ pc,account,every,closed,env,limit,site,ent⟩,
    .front first⟩

end ProvableZdr.Llama2c.RunState.Machine
