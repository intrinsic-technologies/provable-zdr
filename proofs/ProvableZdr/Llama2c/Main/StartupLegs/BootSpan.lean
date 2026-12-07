import ProvableZdr.Llama2c.Main.StartupLegs.Ordinary
import ProvableZdr.Llama2c.Main.StartupLegs.InitReplay
import ProvableZdr.Llama2c.Main.StartupLegs.Decode
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Init
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Boot
import ProvableZdr.Llama2c.Main.StartupLegs.Facts
import ProvableZdr.Llama2c.Main.Startup.StatusContinuation
import ProvableZdr.Llama2c.Main.Startup.InstructionCRT

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status
open Mallocng.ScratchDepth.Interior Spec Concrete CallLegs

/-- The real initializer entry after isolating the native caller frames. The
    musl proof starts on its original input and is retimed to the reached VM. -/
structure InitEntry (l : Launch) (ds : List Decision) where
  call : Musl.InitLibcCall
  input : Input l.initial call
  x : State Img.image
  t : Thread KernelData
  physical : Physical l x.machine
  state : x.machine = atPrefix l ds
  outside : OutsidePrefix l [] ds
  agrees : Agrees Img.instrs.lifting x
  running : Running x l.tid t
  only : OnlyTask x.machine l.tid
  scope : Scope.inside t
  caller : StackAt callerMask t.fn t.stack
  es : fswES x.machine.FP87_Status = 0
  path : CallSteps Img.instrs.lifting l.tid replyHistory ExpiryKeeps
    (AfterTimers (fun rs u => ∃ o, ReturnThread Img.image [] o u ∧ Initialized l.initial call o rs))
    initBudget [] t

private theorem initStatus {l : Launch} {c : Musl.InitLibcCall} {m t x stack} (h : Input l.initial c)
    (entry : Thread.enterFn Img.image "__init_libc" c.args m stack = some t)
    (ag : Agrees Img.instrs.lifting x) (hr : Running x l.tid t) : fswES x.machine.FP87_Status = 0 := by
  rw [Thread.enterFn_of_func initFn,Thread.enter_of_func initFn] at entry
  cases entry
  have ⟨_,read⟩ := (runningRel ag hr).boundary.at_knows 48 48 (by
    change (48,48) ∈ entryMap (Img.Fn.__init_libc.live 0)
    decide +kernel)
  have sw : c.args[48].get 16 = fswRest x.machine.FP87_Status := congrArg (Value.get 16) read
  rw [←fswES_fswRest,←sw,h.fp.sw,regsOf_get]
  exact (fswES_fswRest _).trans (loadedWith_x87Reset (startupLaunch l).loaded).2.2.2.1

private theorem enterShift {t : Thread KernelData} {c : Musl.InitLibcCall} {stack}
    (entry : Thread.enterFn Img.image "__init_libc" c.args c.mem stack = some t)
    (k : KernelData) : Thread.enterFn Img.image "__init_libc" c.args k stack = some (t.withStore k) := by
  rw [Thread.enterFn_of_func initFn,Thread.enter_of_func initFn] at entry ⊢
  cases entry
  rfl

private theorem reachedInit {l : Launch} {t u c} (boot : AtInit l.initial l.tid t u c)
    {ds x v} (outside : OutsidePrefix l [] ds) (state : x.machine = atPrefix l ds)
    (physical : Physical l x.machine) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid v)
    (shift : Shifted u v) : Nonempty (InitEntry l ds) := by
  obtain ⟨k,times,rfl⟩ := shift
  have real := enterShift boot.target k
  obtain ⟨y,same,ay,ry,inside,actual⟩ := isolate real ag run
  obtain ⟨task,proc,alone,_,_⟩ := physical.kernel.staged
  have only : OnlyTask y.machine l.tid := by
    rw [same]
    intro t other found
    have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [alone.alone,List.mem_singleton] at member
    exact congrArg Prod.fst member
  have nominal := Thread.enterFn_stack (img:=Img.image) (f:="__init_libc") (args:=c.args) (m:=c.mem)
    (stack:=initFrames Boot.frames) []
  rw [boot.target] at nominal
  have taskEntry : CallsTaskEntry c.mem l.tid := by
    obtain ⟨back,stores⟩ := boot.input.memory.eq
    rw [stores]
    refine ⟨boot.running.current,?_⟩
    intro id other found
    exact (Concrete.start (launchFacts l)).1.onlyTask id other found
  obtain ⟨I,game,live⟩ := initProgress (startupLaunch l).loaded l.ok.child.2.1 boot.input nominal taskEntry
  have diff : Shifted (u.withStack []) ((u.withStore k).withStack []) := ⟨k,times,rfl⟩
  exact ⟨⟨c,boot.input,y,_,same ▸ physical,same.trans state,outside,ay,ry,only,inside,stackAtEntry actual,
    initStatus boot.input actual ay ry,initAtShift Locality.initTable game live diff ay ry inside⟩⟩

theorem bootRanked (l : Launch) :
    WalkUntil l (fun ds => Nonempty (InitEntry l ds))
      (OrdinaryState l (fun ds => Nonempty (InitEntry l ds)) Boot.prefixNames) := by
  apply scopedUntil Locality.bootTable
  · intro name mem
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem))
  · intro x t ag run mem i
    apply observedRun i (Instruction.crtAllowed ag run ?_)
    simp only [Boot.prefixNames,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    grind only

theorem startBoot (l : Launch) (here : Here carry l .elf l.initial) :
    ∃ n ≤ 22 + armedCount l.initial.external,
      OrdinaryState l (fun ds => Nonempty (InitEntry l ds)) Boot.prefixNames [] n := by
  obtain ⟨t,u,c,boot⟩ := ProvableZdr.Llama2c.Main.Startup.fromLaunch (startupLaunch l)
  obtain ⟨n,cap,scope⟩ := boot.path
  let post : OrdinaryPost l (fun ds => Nonempty (InitEntry l ds)) [] :=
    ⟨Shifted u,fun {_ _ _ _ _} tm h found target armed => h.afterTimer tm found target armed,
      fun pre state physical ag run done_ => by simpa using reachedInit boot pre state physical ag run done_⟩
  have physical : Physical l l.initial := ⟨here.1.2.2,here.2.2.1,(launchFacts l).kernel,
    inodesUnmappedAtLaunch l,rfl,singleSpaceAtLaunch l⟩
  exact ⟨_,Nat.add_le_add_right cap _,[],[],post,_,t,u,n,rfl,OutsidePrefix.start rfl,rfl,physical,
    boot.agrees,boot.running,here.2.1.onlyTask,scope,Shifted.start u,rfl⟩

end ProvableZdr.Llama2c.Composition.Startup
