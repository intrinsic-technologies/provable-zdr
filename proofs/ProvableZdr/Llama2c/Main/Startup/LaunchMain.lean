import ProvableZdr.Llama2c.Main.Startup.MainHandoff
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Spec.Llama2c

noncomputable abbrev mainThread (d : Call) : Thread KernelData :=
  ⟨"main",0,0,⟨d.args,Img.Fn.main.b0 Img.place_main,d.mem⟩,Runtime.frames 2 Runtime.mainPC Boot.frames⟩

theorem mainEntered (d : Call) : Thread.enterFn Img.image "main" d.args d.mem
    (Runtime.frames 2 Runtime.mainPC Boot.frames)=some (mainThread d) := by
  rw [Thread.enterFn_of_func Main.lookup]; rfl

/-- Expiring a timer changes the clock and file readiness. Main reads the
    same stack, literals, registers, and constructor return word. -/
private theorem MainInput.expired {s o d} (h : MainInput s o d) (file state deadline time) {opened}
    (found : d.mem.openFiles.openFiles.get? file=some opened) (target : opened.target=.timerfd state)
    (due : state.timer=.armed deadline) :
    MainInput s o ⟨d.args,expiredKernel d.mem file state deadline time⟩ := by
  obtain ⟨ptr,g⟩ := h.geometry
  let k := expiredKernel d.mem file state deadline time
  have space : Memory.space k=Memory.space d.mem := rfl
  have args : Argv.LaunchArgs k (Boot.initialRsp s) ptr :=
    ⟨g.args.argc,g.args.range,g.args.slot,g.args.last,fun i =>
      ⟨(g.args.strings i).1,(g.args.strings i).2.1,(g.args.strings i).2.2⟩,g.args.pathLimit⟩
  have lit : Argv.Literals k := ⟨g.literals.jump,g.literals.unit,g.literals.bits,g.literals.emin⟩
  obtain ⟨n,xs,tm,late⟩ := h.memory
  exact ⟨⟨ptr,args,g.vector,g.upper,g.lower,g.injective.of_space space,lit,g.frame.ofSpace space,
    g.scratch.ofSpace space⟩,h.argc,h.argv,h.envp,h.rsp,h.aligned,h.pc,⟨n,xs,tm,late.appendExpiry time found target due⟩,h.df,h.fs,h.status,h.controls⟩

/-- Entry in the game, including the actual ordered startup replies and
    every timer expiry allowed before the first instruction of main. -/
def MainReached {α : Type} (s : KernelState) (c : InitLibcCall) (obs : KernelState → Decision → List α)
    (base acc : List α) (u : Thread KernelData) : Prop :=
  ∃ o rs d, Initialized s c o rs ∧ (∀ r∈rs, replyRule r) ∧ acc=base++callsObserved obs rs ∧
    MainInput s o d ∧ u=mainThread d

private theorem atMain {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} {s c o rs d}
    (obs : KernelState → Decision → List α) (base : List α)
    (done_ : Initialized s c o rs) (input : MainInput s o d) :
    CallsSegment L tid obs (MainReached s c obs base) 0 (base++callsObserved obs rs) (mainThread d) := by
  refine ⟨fun _ => MainReached s c obs base,fun _ _ _ e => .inl e,?_,
    o,rs,d,done_,startupReplies done_,rfl,input,rfl⟩
  rintro _ _ a u file opened state deadline time ⟨o,rs,d,init,io,hist,ready,rfl⟩ hf ht hd
  exact ⟨o,rs,_,init,io,hist,ready.expired file state deadline time hf ht hd,rfl⟩

/-- The VM thread starts in agreement with each allowed Linux launch. Its
    first main instruction is reached within the startup budget plus 48
    stage-two instructions, with the release argv and the atof stack ready. -/
theorem mainFromLaunch {s tid launch input}
    (load : Launch.Startup elfBytes s tid launch input) :
    ∃ (t : Thread KernelData) (c : InitLibcCall),
      Thread.enterFn Img.image "_start" (argsOf (Machine.ThreadContext.capture s)) s.external []=some t ∧
      Agrees Img.instrs.lifting (launchThread Img.image s tid (some t)) ∧
      Running (launchThread Img.image s tid (some t)) tid t ∧ Input s c ∧
      ∀ (α : Type) (obs : KernelState → Decision → List α) (base : List α),
        CallsSegment Img.instrs.lifting tid obs (MainReached s c obs base) (22+initBudget+9+48) base t := by
  obtain ⟨t,c,ent,ag,running,h,stage⟩ := stage2FromLaunch load
  refine ⟨t,c,ent,ag,running,h,?_⟩
  intro α obs base
  apply CallsInvariant.bind (stage α obs base)
  intro acc u endpoint
  obtain ⟨o,rs,v,m,done_,rfl,_,path,slot,target,ready⟩ := mainHandoff load.loaded h endpoint
  obtain ⟨d,hand,call⟩ := Runtime.enterMain v m Boot.frames slot target
  rw [mainEntered] at call
  obtain ⟨k,cap,steps⟩ := path.trans (StepsLe.blockAt stageFn call
    (by decide : max 1 (Img.Fn.libc_start_main_stage2.counts 1).length≤4))
  obtain ⟨_,_,b,n,_,_,_,_,rfl⟩ := endpoint
  exact (CallsInvariant.steps (fun loc => loc _ _ 0 _ stageFn rfl) steps
    (atMain obs base done_ (ready d hand))).mono (by omega)

end ProvableZdr.Llama2c.Main.Startup
