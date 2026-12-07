import ProvableZdr.Llama2c.Main.Startup.StatusCaller
import ProvableZdr.Llama2c.Main.Startup.StatusHandoff

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl Spec.Llama2c X86Proofs.CFG

/-- At the actual entry to __init_libc the live register map still includes
    the status slot. The CRT pushes preserved the loader's value there. -/
theorem initES {s c t x tid stack launch input}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (entry : Thread.enterFn Img.image "__init_libc" c.args c.mem stack = some t)
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t) : fswES x.machine.FP87_Status = 0 := by
  rw [Thread.enterFn_of_func initFn,Thread.enter_of_func initFn] at entry
  cases entry
  have ⟨_,read⟩ := (runningRel ag hr).boundary.at_knows 48 48 (by
    change (48,48) ∈ entryMap (Img.Fn.__init_libc.live 0)
    decide +kernel)
  have sw : c.args[48].get 16 = fswRest x.machine.FP87_Status := congrArg (fun v : Value => v.get 16) read
  rw [←fswES_fswRest,←sw,h.fp.sw,regsOf_get]
  exact (fswES_fswRest _).trans (loadedWith_x87Reset load).2.2.2.1

private theorem localTail {n m} (ops : Ops (OpOn KernelData) n m) (b : Body KernelData m)
    (h : ExpiryLocal Img.code (ops.append b)) : ExpiryLocal Img.code b := by
  induction ops with
  | nil => exact h
  | letOp op args rest ih => exact ih b h.2.2

private theorem localDrop {n} (is : InstrsOn KernelData Target Target.sig n) (k : Nat)
    (h : ExpiryLocal Img.code is.block) : ExpiryLocal Img.code (is.drop k).2.block := by
  induction is generalizing k with
  | last => cases k <;> exact h
  | cons map address bytes ops rest ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih k (localTail ops rest.block h)

private theorem cursorLocal {t x} (rel : ThreadAt Img.instrs 0 t x) (loc : ExpiryLocalImage Img.image) :
    ExpiryLocal Img.code t.cursor.body := by
  obtain ⟨e,he,⟨b,hb⟩,is,_,drop,body,_⟩ := rel
  have whole := loc _ _ _ _ (Image.func_of_entry he) hb
  rw [←((Img.instrs.fn t.fn e he).block _ b hb).block] at whole
  have suffix := localDrop _ t.index whole
  rwa [drop,←body] at suffix

/-- Resume the CRT over the same processor that reached the initializer's
    return. Its architectural ES supplies the main contract after the pops
    and the stage-two tail jump. -/
theorem continueAtReturn {s c x tid u o rs launch input body sys user tty ckpt tok}
    (load : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok) (h : Input s c)
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid u) (only : OnlyTask x.machine tid)
    (ret : ReturnThread Img.image [] o u) (init : Initialized s c o rs)
    (stack : StackAt callerMask u.fn u.stack) (inside : Scope.inside u) (es : fswES x.machine.FP87_Status = 0)
    {S : LegPlans.Callees} (sat : S.Sat) {E : CallsSpec true} (exitSat : SatisfiesCalls Img.image "exit" E)
    (lim : Nat) {α : Type} (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (base : List α) {P : LegPlans.Out → Prop} (extra : P o)
    (route : RouteAt s c S E lim tid obs Q base (fun out _ _ _ => P out)) :
    ∃ y : MachineState, y.machine = x.machine ∧ Agrees Img.instrs.lifting y ∧
      ∃ t, Running y tid t ∧ CallsSegment Img.instrs.lifting tid obs Q
        (9 + runtimeBudget S E lim) (base ++ callsObserved obs rs) t := by
  obtain ⟨F,lookup,last,empty,out⟩ := ret
  obtain ⟨y,same,ay,ry⟩ := restore ag hr empty stack
  have framed : ReturnThread Img.image (initFrames Boot.frames) o (u.withStack (initFrames Boot.frames)) :=
    ⟨F,lookup,last,rfl,out⟩
  obtain ⟨v,args,step,k,hk,path⟩ := dispatch h init framed
  have atReturn := returnStatus ag hr ⟨F,lookup,last,empty,out⟩ stack inside
  have endES : fswES (v[48].get 16) = 0 := by
    have sw : v[48] = o.values[48] := args.controls 48 (by decide)
    rw [sw,atReturn,fswES_fswRest,es]
  have task : CallsTaskEntry (u.withStack (initFrames Boot.frames)).cursor.store tid :=
    (runningRel ay ry).store ▸ ⟨ry.current,same ▸ only⟩
  have after : CallsTaskEntry (afterInit o).cursor.store tid := task.of_tasks
    (by rw [thread_step_store step]) (by rw [thread_step_store step])
  have live : CallsTaskEntry (stageThread v o.store).cursor.store tid := after
  have stage : StageForRuntime s c (fun out _ _ _ => P out) obs base (base ++ callsObserved obs rs) (stageThread v o.store) :=
    ⟨o,rs,v,o.store,init,args,.refl _,endES,extra,rfl,rfl⟩
  have tail := runtimeFromStage load h sat exitSat lim obs Q base stage live route
  refine ⟨y,same,ay,_,ry,?_⟩
  exact (CallsInvariant.steps (fun loc => cursorLocal (runningRel ay ry).boundary loc) (.succ step path) tail).mono (by omega)

end ProvableZdr.Llama2c.Main.Startup.Status
