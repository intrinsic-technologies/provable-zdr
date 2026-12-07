import ProvableZdr.Llama2c.Main.Startup.Dispatch
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Spec.Llama2c
open LinuxUserPrelude (LoadedWith)

/-- The initializer's uniform context size is 31: an empty environment,
    21 auxiliary entries, four name bytes and six program headers. -/
theorem startupSize {s c} (h : Input s c) : c.ctxSize=31 := by
  rw [InitLibcCall.ctxSize,h.envs,h.tables.count,h.name.1,h.headers.1]; decide +kernel

noncomputable abbrev initBudget := callsBudget Img.image "__init_libc" (initLibcSpec Img.image syms) 31

private theorem current {s c tid launch input} (h : Input s c)
    (load : LoadedWith Spec.P Img.elfBytes input launch s tid) : CallsTaskEntry c.mem tid := by
  obtain ⟨p,ch,read,_,ok⟩ := load
  have launch : CallsTaskEntry s.external tid := by
    rw [load_ok_eq_build ok (elf_static read)]
    exact ⟨build_current p input _ ch tid none,build_only p input _ ch tid none⟩
  obtain ⟨b,eq⟩ := h.memory.eq
  rw [eq]; exact launch.of_tasks rfl rfl

/-- An actual stage-two entry, with the precise two-call history up to it.
    A timer can expire at the entry before stage two takes its first step. -/
def StageEntry {α : Type} (s : KernelState) (c : InitLibcCall) (obs : KernelState → Decision → List α)
    (base acc : List α) (u : Thread KernelData) : Prop :=
  ∃ o rs v m, Initialized s c o rs ∧ StageArgs s o v ∧ TimersExpired o.store m ∧
    acc=base++callsObserved obs rs ∧ u=stageThread v m

private theorem atStage {K : Knows} {L : Lifting Img.image K} {tid : Tid} {s c} {α : Type}
    {obs : KernelState → Decision → List α} {base o rs v}
    (done_ : Initialized s c o rs) (args : StageArgs s o v) :
    CallsSegment L tid obs (StageEntry s c obs base) 0 (base++callsObserved obs rs) (stageThread v o.store) := by
  refine ⟨fun _ a u => StageEntry s c obs base a u,fun _ _ _ end_ => .inl end_,?_,
    o,rs,v,o.store,done_,args,.refl _,rfl,rfl⟩
  rintro _ _ a u file opened state deadline time ⟨o,rs,v,m,done_,args,tm,acc,rfl⟩ hf ht hd
  exact ⟨o,rs,v,_,done_,args,tm.appendExpiry time hf ht hd,acc,rfl⟩

/-- From the VM thread agreeing with the Linux launch through every reply to
    libc startup, to the frozen stage-two entry with main, argc, argv and FS.
    The same budget works for all allowed launches and all observation maps. -/
theorem stage2FromLaunch {s tid launch input}
    (load : Launch.Startup elfBytes s tid launch input) :
    ∃ (t : Thread KernelData) (c : InitLibcCall),
      Thread.enterFn Img.image "_start" (argsOf (Machine.ThreadContext.capture s)) s.external []=some t ∧
      Agrees Img.instrs.lifting (launchThread Img.image s tid (some t)) ∧
      Running (launchThread Img.image s tid (some t)) tid t ∧ Input s c ∧
      ∀ (α : Type) (obs : KernelState → Decision → List α) (base : List α),
        CallsSegment Img.instrs.lifting tid obs (StageEntry s c obs base) (22+initBudget+9) base t := by
  obtain ⟨t,u,c,reach⟩ := fromLaunch load
  have h := reach.input
  have admits : (initLibcSpec Img.image syms).pre c c.args c.mem := ⟨rfl,rfl,libcOk load.loaded load.tidLimit h⟩
  obtain ⟨u',target,segment⟩ := Registry.initLibc.budget 31 c c.args c.mem (Nat.le_of_eq (startupSize h)) admits
    (initFrames Boot.frames)
  have eq : u'=u := Option.some.inj (target.symm.trans reach.target)
  subst u'
  have live := current h load.loaded
  refine ⟨t,c,reach.start,reach.agrees,reach.running,h,?_⟩
  intro α obs base
  have run := segment _ Img.instrs.lifting tid live.current live.alone α obs base
  have tail := run.thenNext (R:=StageEntry s c obs base) (b:=9) (fun a th end_ => by
    rcases end_ with ⟨F,o,rs,hF,last,stack,out,post,rfl⟩ | ⟨_,rs,crashed,_⟩
    · have done_ := initialized load.loaded h post
      obtain ⟨v,args,step,n,hn,path⟩ := dispatch h done_ ⟨F,hF,last,stack,out⟩
      have block := CallsInvariant.steps (fun loc => loc _ _ 1 _ libcFn rfl) path
        (atStage (L:=Img.instrs.lifting) (tid:=tid) (obs:=obs) (base:=base) done_ args)
      exact .step step (block.mono (by omega))
    · exact (h.tables.plain crashed.2.1).elim)
  obtain ⟨n,le,path⟩ := reach.steps
  exact (CallsInvariant.steps (fun loc => loc.enterFn reach.start) path tail).mono (by change n+(initBudget+9)≤22+initBudget+9; omega)

end ProvableZdr.Llama2c.Main.Startup
