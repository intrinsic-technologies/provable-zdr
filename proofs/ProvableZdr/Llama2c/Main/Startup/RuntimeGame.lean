import ProvableZdr.Llama2c.Main.Startup.LaunchMain

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Spec.Llama2c

/-- The obligations left at main after the frozen constructor and indirect
    call. The plan starts with the first builder, after argument parsing. -/
structure MainRoute {α : Type} (S : LegPlans.Callees) (E : CallsSpec true) (lim : Nat) (tid : Tid)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (base : List α)
    (d : Call) where
  plan : LegPlans.Plan
  caller : plan.caller=d
  size : plan.limit≤lim
  parsed : ∀ v m, Argv.At plan.caller 5 v m → plan.holds (some .transformer) v m []
  run : LegPlans.Ready S plan
  normal : ∀ o rs, LegPlans.normal plan o rs → Writable Img.image.code o.store (word o.values 4-8) 8 ∧
    ∀ x, Runtime.ExitArgs o x → Nonempty (Runtime.Shutdown E lim x Img.instrs.knows tid obs Q
      (base++callsObserved obs rs))
  stopped : ∀ t rs, Calls.Stopped Img.image tid t → plan.exits tid t rs → Q (base++callsObserved obs rs) t
  fault : ∀ t rs, Nonempty (StoreFaultThread Img.instrs.knows Img.image tid t) →
    plan.faults Img.instrs.knows tid t rs → Q (base++callsObserved obs rs) t

/-- A strengthened stage-two endpoint. The initializer proof can carry its
    own heap, FILE and trace facts on exactly the output and store it reached. -/
def StageForRuntime {α : Type} (s : KernelState) (c : InitLibcCall)
    (P : LegPlans.Out → LegPlans.Replies → Regs → KernelData → Prop) (obs : KernelState → Decision → List α)
    (base acc : List α) (u : Thread KernelData) : Prop :=
  ∃ o rs b n, Initialized s c o rs ∧ StageArgs s o b ∧ TimersExpired o.store n ∧
    fswES (b[48].get 16)=0 ∧ P o rs b n ∧ acc=base++callsObserved obs rs ∧ u=stageThread b n

/-- The productive-step budget reserved once the actual stage-two entry has been reached. -/
noncomputable abbrev runtimeBudget (S : LegPlans.Callees) (E : CallsSpec true) (lim : Nat) : Nat :=
  44+(4+callsBudget Img.image "main" (Main.spec S) lim+(2+callsBudget Img.image "exit" E lim+1))

/-- Callee admissions and shutdown at the particular main activation reached
    from the initializer's return. -/
abbrev RouteAt {α : Type} (s : KernelState) (c : InitLibcCall) (S : LegPlans.Callees) (E : CallsSpec true)
    (lim : Nat) (tid : Tid) (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (base : List α) (P : LegPlans.Out → LegPlans.Replies → Regs → KernelData → Prop) : Prop :=
  ∀ o rs b n d, P o rs b n → Initialized s c o rs → (∀ r∈rs, replyRule r) →
    StepsLe Img.image 48 (stageThread b n) (mainThread d) → MainInput s o d → CallsTaskEntry d.mem tid →
    Nonempty (MainRoute S E lim tid obs Q (base++callsObserved obs rs) d)

/-- The continuation at an individual reached stage-two thread, with its
    observations and productive budget independent of how the prefix ran. -/
theorem runtimeFromStage {s c tid launch input body sys user tty ckpt tok}
    (load : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok) (h : Input s c)
    {S : LegPlans.Callees} (sat : S.Sat) {E : CallsSpec true} (exitSat : SatisfiesCalls Img.image "exit" E)
    (lim : Nat) {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (base : List α) {P : LegPlans.Out → LegPlans.Replies → Regs → KernelData → Prop} {acc u}
    (atStage : StageForRuntime s c P obs base acc u) (task : CallsTaskEntry u.cursor.store tid)
    (route : RouteAt s c S E lim tid obs Q base P) :
    CallsSegment Img.instrs.lifting tid obs Q (runtimeBudget S E lim) acc u := by
  obtain ⟨o,rs,b,n,init,args,tm,es,extra,rfl,rfl⟩ := atStage
  obtain ⟨v,m,walk,slot,target,hand⟩ := mainHandoffAt load.loaded h init args tm
  have ⟨k,cap,path⟩ := walk
  have current : CallsTaskEntry m tid := by
    change CallsTaskEntry (Constructor.returned v m).cursor.store tid
    rw [stepsN_store path]
    exact task.of_tasks rfl rfl
  have tail := Runtime.mainToExitAt (L:=Img.instrs.lifting) (Q:=Q) (base:=base++callsObserved obs rs)
    v m Boot.frames current slot target (Main.contract sat) exitSat (lim:=lim) (fun d mainCall edge => by
      have atMain := hand d mainCall
      have liveD : CallsTaskEntry d.mem tid := by
        rw [mainCall.store]
        obtain ⟨_,mem⟩ := memStore_kernel_eq m (word v 4-8) Runtime.mainPC
        rw [mem]; exact current.of_tasks rfl rfl
      rw [mainEntered] at edge
      have reached := walk.trans (StepsLe.blockAt stageFn edge
        (by decide : max 1 (Img.Fn.libc_start_main_stage2.counts 1).length≤4))
      obtain ⟨r⟩ := route o rs b n d extra init (startupReplies init) reached atMain liveD
      obtain ⟨ptr,g⟩ := atMain.geometry
      have fp := atMain.controls (show fswES (o.values[48].get 16)=0 from args.controls 48 (by decide) ▸ es)
      have count : (word d.args 7).setWidth 32=12 := by rw [atMain.argc]; decide
      exact ⟨r.plan,r.caller,r.size,Ready.ofGeometry (by rw [r.caller]; exact g) (by rw [r.caller]; exact count) (by rw [r.caller]; exact fp)
        r.parsed r.run,r.normal,r.stopped,fun t io cert => r.fault t io (cert.elim id id)⟩)
  exact (CallsInvariant.steps (fun loc => loc _ _ 0 _ stageFn rfl) path tail).mono (by unfold runtimeBudget; omega)

/-- Consume a startup segment that carries ES and the caller's reached
    invariant. Main and exit observe the startup replies before their own.
    The route receives a counted path to the particular activation of main. -/
theorem runtimeOfStageGame {s c tid launch input body sys user tty ckpt tok}
    (load : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok) (h : Input s c)
    {S : LegPlans.Callees} (sat : S.Sat) {E : CallsSpec true} (exitSat : SatisfiesCalls Img.image "exit" E)
    (lim : Nat) {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (base : List α) {P : LegPlans.Out → LegPlans.Replies → Regs → KernelData → Prop} {t fuel}
    (prefixGame : CallsSegment Img.instrs.lifting tid obs (StageForRuntime s c P obs base) fuel base t)
    (live : CallsTaskEntry t.cursor.store tid)
    (route : ∀ o rs b n d, P o rs b n → Initialized s c o rs → (∀ r∈rs, replyRule r) →
      StepsLe Img.image 48 (stageThread b n) (mainThread d) → MainInput s o d → CallsTaskEntry d.mem tid →
      Nonempty (MainRoute S E lim tid obs Q (base++callsObserved obs rs) d)) :
    CallsSegment Img.instrs.lifting tid obs Q (fuel+
      (44+(4+callsBudget Img.image "main" (Main.spec S) lim+(2+callsBudget Img.image "exit" E lim+1)))) base t := by
  apply CallsInvariant.bind (Calls.taskAtEnd prefixGame live)
  exact fun _ _ reached => runtimeFromStage load h sat exitSat lim obs Q base reached.1 reached.2 route

end ProvableZdr.Llama2c.Main.Startup
