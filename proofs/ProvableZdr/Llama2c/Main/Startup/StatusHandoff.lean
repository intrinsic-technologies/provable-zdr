import ProvableZdr.Llama2c.Main.Startup.StatusKernel
import ProvableZdr.Llama2c.Main.Startup.RuntimeGame

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 8192

/-- Stage two exposes the architectural status at its entry, after the
    initializer's return and the three CRT pops. -/
theorem stageStatus {x : LinuxUserProofs.VM.State Img.image} {tid args mem}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid (stageThread args mem)) :
    args[48].get 16 = fswRest x.machine.FP87_Status := by
  have present : (48,48) ∈ Img.instrs.knows (stageThread args mem) := by
    change (48,48) ∈ entryMap (Img.Fn.libc_start_main_stage2.live 0)
    decide +kernel
  obtain ⟨_,read⟩ := (runningRel ag hr).boundary.at_knows 48 48 present
  exact congrArg (fun v : Value => v.get 16) read

/-- A physical prefix preserving the startup x87 status supplies the ES field
    of the runtime route on its particular reached stage-two activation. -/
theorem stageForRuntime {s c o rs args mem α obs base acc u tid launch input}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (init : Initialized s c o rs) (arg : StageArgs s o args) (tm : TimersExpired o.store mem)
    (hist : acc = base ++ callsObserved (α := α) obs rs) (thread : u = stageThread args mem)
    {P : LegPlans.Out → LegPlans.Replies → Regs → KernelData → Prop} (extra : P o rs args mem)
    {x : LinuxUserProofs.VM.State Img.image} (ag : Agrees Img.instrs.lifting x) (hr : Running x tid u)
    (frame : x.machine.FP87_Status = s.FP87_Status) :
    StageForRuntime s c P obs base acc u := by
  subst u
  obtain ⟨_,_,_,es,_⟩ := loadedWith_x87Reset loaded
  exact ⟨o,rs,args,mem,init,arg,tm,by rw [stageStatus ag hr,frame,fswES_fswRest]; exact es,extra,hist,rfl⟩

/-- Start the main and shutdown game in the agreeing machine state reached
    by the startup prefix. The initializer's abstract contract supplies the
    ordered replies and ABI. The processor supplies the exception summary. -/
theorem runtimeFromMachine {s c tid launch input body sys user tty ckpt tok}
    (load : Spec.Llama2c.L2LaunchFor Img.elfBytes s tid launch input body sys user tty ckpt tok) (h : Input s c)
    {S : LegPlans.Callees} (sat : S.Sat) {E : CallsSpec true} (exitSat : SatisfiesCalls Img.image "exit" E)
    (lim : Nat) {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    {base acc u} (stage : StageEntry s c obs base acc u) {x : LinuxUserProofs.VM.State Img.image}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid u) (only : OnlyTask x.machine tid)
    (frame : x.machine.FP87_Status = s.FP87_Status)
    (route : RouteAt s c S E lim tid obs Q base (fun _ _ _ _ => True)) :
    CallsSegment Img.instrs.lifting tid obs Q (runtimeBudget S E lim) acc u := by
  obtain ⟨o,rs,args,mem,init,arg,tm,hist,thread⟩ := stage
  have task : CallsTaskEntry u.cursor.store tid := (runningRel ag hr).store ▸ ⟨hr.current,only⟩
  exact runtimeFromStage load h sat exitSat lim obs Q base
    (stageForRuntime (P:=fun _ _ _ _ => True) load.loaded init arg tm hist thread trivial ag hr frame) task route

end ProvableZdr.Llama2c.Main.Startup.Status
