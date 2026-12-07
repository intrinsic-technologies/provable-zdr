import ProvableZdr.Llama2c.Musl.Stdio.WriteEntry
import ProvableZdr.Llama2c.Musl.Stdio.WriteProgress
import ProvableZdr.Llama2c.Musl.Stdio.WriterDirection

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img

structure Activation where
  caller : Call
  fd : BitVec 32
  space : AddressSpace
  tty : TtyId

structure Ready (a : Activation) : Prop where
  input : Input a.caller a.fd
  source : Source a.caller a.space
  scratch : Scratch a.caller
  env : Environment a.caller a.fd a.tty
  retLow : a.caller.ret.toNat<Memory.userLimit

/-- The single observed decision, its real pending arguments, both phase
changes, the precise kernel effect on the original bytes and the FILE return. -/
def Post (a : Activation) (o : CFG.Output Value KernelData Reg.count)
    (rs : List (KernelState × Decision)) : Prop :=
  let c := a.caller
  ∃ before answers tid raw kernel resumed v,
    rs=[(before,.reply answers)] ∧ before.external.current=some tid ∧
    PhaseChanged (prepared c) before.external tid ∧
    MadeCall before 20 (fun args => args.arg1=a.fd.signExtend 64 ∧ args.arg2=iovAddr c ∧
      args.arg3=iovCount c ∧ Spec.Llama2c.ttyArgsOk 20 args=true) ∧
    Effect before.external a.tty (outputBytes c) raw kernel ∧ PhaseChanged kernel resumed tid ∧
    word v 0=raw ∧ Loop c (iovAddr c) (iovCount c) (buffered c+count c) v ∧ Returned c v resumed o

def spec : CallsSpec true where
  Ctx := Activation
  pre := fun a v m => v=a.caller.args ∧ m=a.caller.mem ∧ Ready a
  post := Post

abbrev directionSpec := withDirection spec Activation.caller

private theorem tailSegment {a : Activation} (ready : Ready a) {K : Knows} {L : Lifting image K} {tid}
    {α : Type} {obs : KernelState → Decision → List α} {acc} {s : List (Frame KernelData)}
    {y : VM.State image} {regs} (pend : PendingCall y tid "__stdio_write" 11 12 s regs)
    (phase : PhaseChanged (prepared a.caller) y.machine.external tid)
    (req : Request a.caller a.fd (iovAddr a.caller) (iovCount a.caller) (buffered a.caller+count a.caller) regs)
    {raw out scope z answers} (effect : Effect y.machine.external a.tty (outputBytes a.caller) raw out)
    (flag : regs[22]=a.caller.args[22]) (regs' : ReturnedRegs regs raw scope)
    (live : Loop a.caller (iovAddr a.caller) (iovCount a.caller) (buffered a.caller+count a.caller) scope)
    (resume : CallReturns L y answers tid "__stdio_write" 12 s (Fn.__stdio_write.b12 place___stdio_write) out scope z)
    (h : Buffers a.caller y.machine.external a.space (outputBytes a.caller)) (nt : NoArmedTimer y.machine.external) :
    CallsSegment L tid obs (CallsEnd (K:=K) image directionSpec a s tid obs acc) 39 (acc++obs y.machine (.reply answers))
      (block 12 Fn.__stdio_write.b12 scope z.machine.external s) := by
  let c := a.caller
  have e := effect.frame
  have sel : out.currentSpace?=y.machine.external.currentSpace? := by
    simp only [KernelData.currentSpace?,e.2.2.2.2.2.2,KernelData.space?,e.2.2.1]
  have before := phase.memory (phase.current.symm.trans pend.current)
  have fresh := resume.store.memory (e.1.trans pend.current)
  have hs := fresh.1.trans (sel.trans before.1)
  have hb := fresh.2.trans (e.2.2.2.2.1.trans before.2)
  have rv : word scope 0=raw := congrArg (Value.get 64) regs'.1
  obtain ⟨room,apart⟩ := ready.scratch.resume ready.input live.sp (congrArg Prod.fst live.controls) hs hb
  obtain ⟨o,path,post⟩ := after live (rv ▸ effect.classify (contentsLength h.contents)) h.small room
    (ResumeFrame.ofPrepared ready.input ready.retLow hs hb) apart
  have entry : Thread.enter image "__stdio_write" 12 scope z.machine.external []=some (block 12 Fn.__stdio_write.b12 scope z.machine.external []) := by
    rw [Thread.enter_of_func lookup]; rfl
  have finalFlag := (Direction.within (by decide) entry path).trans ((regs'.2 22 (by decide) (by decide) (by decide) (by decide)).trans flag)
  have quiet : NoArmedTimer out := by cases effect <;> exact nt
  obtain ⟨t,ref,found,nr,args⟩ := pend.madeCall
  have made : MadeCall y.machine 20 (fun args => args.arg1=a.fd.signExtend 64 ∧ args.arg2=iovAddr c ∧
      args.arg3=iovCount c ∧ Spec.Llama2c.ttyArgsOk 20 args=true) :=
    ⟨t,ref,found,nr.trans req.number,args ▸ ⟨req.descriptor,req.iovec,req.length,req.allowed⟩⟩
  apply CallReturn.segment path rfl s (resume.store.noArmedTimer quiet)
    (fun loc => loc "__stdio_write" _ 12 _ lookup rfl)
  intro u returned
  apply CallsEnd.of_returnThread (rs:=[(y.machine,.reply answers)]) returned
  · exact ⟨⟨y.machine,answers,tid,raw,out,z.machine.external,scope,rfl,pend.current,phase,made,
      effect,resume.store,rv,live,post⟩,finalFlag⟩
  · simp [callsObserved]

/-- Entry through every accepted reply to RET under the original caller.
The decision budget is 30 instructions to the syscall, two kernel decisions,
and at most 39 instructions for normalization, the FILE stores and restoration. -/
theorem directionBudget : ∀ limit, CallsBudgetAt image "__stdio_write" directionSpec limit 71 := by
  intro limit a v m _ hp s
  obtain ⟨rfl,rfl,ready⟩ := hp
  obtain ⟨t,w,args,entry,⟨n,bound,path⟩,sys,req,flag⟩ := requestDirection a.caller ready.input s
  refine ⟨t,entry,?_⟩
  intro K L tid _ _ α obs acc
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image directionSpec a s tid obs acc) (39+2) acc
      (block 11 Fn.__stdio_write.b11 w (prepared a.caller) s) := by
    apply CallsInvariant.inlineSyscall syscallSite (·=args)
    · intro k expired
      have eq := CallReturn.expiry_eq ready.env.afterSpills.2.2.2.2 expired
      subst k
      exact ⟨args,rfl,KernelStep.instruction syscallSite sys⟩
    · intro raw eq y regs k call
      subst raw
      have start := CallReturn.expiry_eq ready.env.afterSpills.2.2.2.2 call.ready
      subst k
      have req' := req.capture call.number call.live
      obtain ⟨buf,⟨desc,permission⟩,quiet,handler,kvm,nt⟩ :=
        ready.env.pending ready.source ready.input call.phase call.pending.current req'
      obtain ⟨perm,ok⟩ := Option.isSome_iff_exists.mp permission
      refine ⟨progress call.agrees call.pending call.alone req' quiet buf desc ok kvm handler,?_⟩
      intro answers z u step running
      rcases vmReply call.agrees call.pending req' quiet buf desc kvm handler answers with
        reject|⟨value,out,scope,z',effect,registers,live,resume⟩
      · rw [reject] at step; contradiction
      · have states := resume.step.symm.trans step
        cases states
        have same := running.thread_eq resume.running
        subst u
        have df := (call.live 22 (by decide) (by decide +kernel)).trans flag
        exact tailSegment ready call.pending call.phase req' effect df registers live resume buf nt
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) path site).mono (by omega)

theorem budget (limit : Nat) : CallsBudgetAt image "__stdio_write" spec limit 71 :=
  forgetDirection (directionBudget limit)

theorem contract : SatisfiesCalls image "__stdio_write" spec := fun limit => ⟨71,budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
