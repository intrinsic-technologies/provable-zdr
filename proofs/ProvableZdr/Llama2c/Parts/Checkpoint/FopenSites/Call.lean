import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Replay
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Mallocng Mallocng.ScratchDepth.Interior Img Musl.Stdio Interior FopenFcloseHandoff
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

noncomputable abbrev b1 (o : Fdopen.Out) :=
  block 1 (Fn.read_checkpoint.b1 place_read_checkpoint) o.values o.store []

/-- The ranked replay supplies the return post and its native replies. A successful
    return also carries the malloc witness and its own open-result log. -/
structure Returned (l : Launch) (ds0 : List Decision) (H0 : HeapState)
    (a : Fopen.Context) (now : List Decision) (y : State image) (o : Fdopen.Out)
    (rs : List Fopen.Event) : Prop where
  post : (Fopen.timerSpec l.tid).post a o rs
  agrees : Agrees instrs.lifting y
  running : Running y l.tid (b1 o)
  only : OnlyTask y.machine l.tid
  path : ReaderExtra l ds0 y.machine.external
  failed : word o.values 0 = 0 → ReaderFrame l ds0 H0 .failedOpen now y.machine
  opened : word o.values 0 ≠ 0 → ∃ (p : FileMalloc l) (n : Fdopen.Out) (log : List Fopen.Event),
    p.a = a ∧ p.openResult n o log ∧ FileOwner p ∧ ReaderPathApart l ds0 p.J ∧
      ReaderSentinels l ds0 y.machine.external ∧
      ReaderFrame l ds0 H0 (.fileOpen (word o.values 0) p.J) now y.machine

theorem ranked {l ds0 H0 a v ds x t}
    (atX : AtThread l ds0 H0 .start ds x t) (regs : ReaderCallEntry l ds0 v)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) = some t) :
    GenericRankedReturnLogged l ds x (frames 1 0x401f8c []) (Fopen.timerSpec l.tid) a := by
  have sp : word v 4 = reg x.machine .rsp := by
    have run := atX.running
    rw [Thread.enterFn_of_func Fopen.lookup] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation atX.agrees run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2
  have floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [←sp,regs.rsp]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
    have lo := atX.frame.statics.floor
    rw [rsp_sub_toNat (by omega)]
    omega
  obtain ⟨_,_,staged,_,_⟩ := atX.frame.kernel.staged
  exact fopenRankedReturn (entry:=ds) pre enter atX.agrees atX.running atX.only floor
    atX.frame.kernel.socketAbsent staged.zombies

theorem atReturn {l ds0 H0 a v ds t outer p u o rs i} {x y z : State image}
    (rules : LocalRules) (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (ctx : ReaderFopenContext l ds0 H0 a) (regs : ReaderCallEntry l ds0 v)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (entry : CallEntry l "fopen" v ds x t outer)
    (ob : CallObligations l (Fopen.timerSpec l.tid) a ds x outer)
    (shape : layout l ds0 v x.machine.external) (path : pathAt l ds0 x.machine.external)
    (ins : AllocatorInterior l instrs ds x outer (ds ++ p) z) (log : NativeReplies l ds (ds ++ p) rs)
    (run : Running z l.tid u) (ret : ReturnThread image outer o u)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y [])
    (ag : Agrees instrs.lifting y) (run' : Running y l.tid (b1 o)) (only : OnlyTask y.machine l.tid)
    (phys : ReaderPhysical l y.machine) (kern : KernelFacts l y.machine) :
    Returned l ds0 H0 a ((ds ++ p) ++ [.run i]) y o rs := by
  have nx := rowPrefixNext ins.physical.1 (ins.physical.2.symm ▸ (step_next go).1)
  obtain ⟨out,off⟩ := ob.retOutside ins run ret
  have outside : OrdinaryTravel.OutsideHeap l ((ds ++ p) ++ [.run i]) := by
    apply out.travel (List.prefix_append _ _)
    intro q preQ _ lt
    have le := preQ.length_le
    simp only [List.length_append,List.length_singleton] at lt le
    obtain rfl := preQ.eq_of_length_le (by simp only [List.length_append]; omega)
    exact off
  have rr : ReaderRet l ds x outer o ((ds ++ p) ++ [.run i]) y :=
    ⟨p,z,u,i,rs,ins,log,run,ret,go,rfl⟩
  have store : o.store = y.machine.external := (running_relation ag run').store
  have extra := pathAt_iff_extra.mp path
  refine ⟨post,ag,run',only,?_,?_,?_⟩
  · by_cases h : word o.values 0 = 0
    · exact rules.afterFopenNullExtra l frame extra pre ctx regs entry post h rr nx.1 nx.2 outside store phys kern
    · exact rules.afterFopenExtra l frame extra pre ctx regs entry post h rr nx.1 nx.2 outside store phys kern
  · intro h
    exact rules.afterFopenNull l frame pre ctx regs entry post h rr nx.1 nx.2 outside store phys kern
  · intro h
    obtain ⟨file,n,events,eqn,res,owner,after_,apart⟩ :=
      rules.afterFopenMallocWithPathApart frame pre ctx regs entry post h rr nx.1 nx.2 outside store phys kern
    exact ⟨file,n,events,eqn,res,owner,apart,
      rules.afterFopenSentinels l frame shape.sentinels' pre ctx regs entry post h
        ⟨file,n,events,eqn,res⟩ rr nx.1 nx.2 outside store phys kern,after_⟩

theorem callSites {l ds0 H0 a v ds x t}
    (rules : LocalRules) (atX : AtThread l ds0 H0 .start ds x t)
    (ctx : ReaderFopenContext l ds0 H0 a) (regs : ReaderCallEntry l ds0 v)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external) (pc : a.caller.ret = 0x401f8c)
    (enter : Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) = some t)
    (shape : layout l ds0 v x.machine.external) (path : pathAt l ds0 x.machine.external)
    (stop : Pin) (finish : ∀ {q y o rs}, Returned l ds0 H0 a q y o rs → stop l q)
    (tail : List Decision) (live : (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted) :
    SiteFacts l (ds ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l (ds ++ front) := by
  let outer := frames 1 0x401f8c []
  have frame := atX.frame
  have entry : CallEntry l "fopen" v ds x t outer :=
    ⟨enter,frame.ex,frame.at_,atX.agrees,atX.running,atX.only,frame.physical,frame.kernel⟩
  have ob := rules.checkpointFopenObligations l frame pre ctx regs (rules.checkpointFopenNoLockfile l) entry
  have checked := FopenSites.ranked atX regs pre enter
  obtain ⟨n,segments⟩ := (fopenTimerContract l.tid).callSteps_mayFault pre enter
  have steps := segments instrs.knows instrs.lifting l.tid atX.running.current atX.only _ ReplyHistory []
  have rank : ScopedRank l (Fopen.timerSpec l.tid) a outer (n+1) [] x :=
    .running atX.agrees atX.running atX.only steps
  have popped {o rs} (post : (Fopen.timerSpec l.tid).post a o rs) :
      Thread.ret image outer o = .next (b1 o) := retTo rfl (pc ▸ post.1.1)
  have inside : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  suffices h : SiteFacts l ((ds ++ []) ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ []) ++ front) by
    simpa only [List.append_nil] using h
  apply ConfigSites.replay ob checked (fun _ _ h => h.elim) stop (fun _ _ h => ⟨_,popped h⟩) _ tail
    inside logged rank frame.physical frame.kernel (by simpa using live)
  intro p z u o rs i y back ins log run ret post pop go ag run' only phys kern
  cases (popped post).symm.trans pop
  exact finish (FopenSites.atReturn rules frame ctx regs pre entry ob shape path ins log run ret post go ag run' only phys kern)

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites
