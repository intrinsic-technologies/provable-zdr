import ProvableZdr.Llama2c.Musl.Stdio.FopenSuccess

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
/-- Both release paths in the actual public fopen. Each accepted open error,
allocator result and cleanup reply has a return and a release-allowed trace. -/
theorem budget {tid limit n} (wrap : CallsBudgetAt image "__fdopen" (Fdopen.spec tid) limit n) :
    CallsBudgetAt image "fopen" (spec tid) limit (n+354) := by
  intro a v m bound pre s
  obtain ⟨⟨rfl,rfl⟩,current,h⟩ := pre
  obtain ⟨t,w,raw,ent,⟨cost,cap,path⟩,sys,req,df⟩ := request h.layout s
  refine ⟨t,ent,?_⟩
  intro K L thread cur alone α obs base
  have same := Option.some.inj (cur.symm.trans current); subst thread
  have held := save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  obtain ⟨b,stored⟩ := held.eq
  have init : input a.caller={a.caller.mem with backing:=b} := stored
  have nt : NoArmedTimer (input a.caller) := by rw [init]; exact h.unarmed
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) ((n+42)+2)
      base (block 4 Fn.fopen.b4 w (input a.caller) s) := by
    apply CallsInvariant.inlineSyscall openSite (·=raw)
    · intro k expired; obtain rfl := CallReturn.expiry_eq nt expired; exact ⟨_,rfl,sys⟩
    · intro args eq y regs k call
      subst args
      obtain rfl := CallReturn.expiry_eq nt call.ready
      have before := call.phase.current.symm.trans call.pending.current
      have phase := call.phase
      obtain ⟨env⟩ := h.resources
      obtain ⟨room⟩ := kernelPhase env phase before
      have fs : y.machine.external.fileSystem=a.initial.external.fileSystem := by
        have same := congrArg KernelData.fileSystem phase.eq_tasks
        change y.machine.external.fileSystem=(input a.caller).fileSystem at same
        rw [same,init]; exact h.fs
      have nq := phase.noArmedTimer nt
      have quiet : Musl.CallsReady (input a.caller) := by
        rw [init]; exact ⟨h.quiet.quiet,⟨h.quiet.kvm.files,h.quiet.kvm.vms⟩,h.quiet.noHandler⟩
      have kernel := Musl.CallsReady.phase phase quiet
      obtain ⟨live,flag⟩ := capture req call.number call.live
      obtain ⟨progress,replies⟩ := every h.files live call.agrees call.pending call.alone room fs kernel.quiet nq (kernel.noHandler _ _)
      refine ⟨progress,?_⟩
      intro answers z u step running
      rcases replies answers with reject|⟨rawValue,k,reply,scope,state,regs',resume⟩
      · rw [reject] at step; contradiction
      · cases resume.step.symm.trans step
        have threadEq := running.thread_eq resume.running; subst u
        let event : Event := (y.machine,.reply answers)
        have rec_ : Reply a tid event rawValue z.machine.external :=
          ⟨openCompleted h.files live room fs call.pending kernel.quiet call.agrees (kernel.noHandler _ _) regs' resume,phase,call.pending.current,⟨k,reply,resume.store⟩⟩
        have mem := ReplyMemory.after phase call.pending.current reply resume.store rfl
        have r := savedOnReply live regs'
        have ax : word scope 0=rawValue := congrArg (Value.get 64) regs'.1
        have noTimer := resume.store.noArmedTimer (Fopen.quiet reply nq)
        have fields := memory reply
        have kcur := fields.1.trans call.pending.current
        have tasks : CallsTaskEntry z.machine.external tid :=
          ⟨resume.store.current.trans kcur,resume.onlyTask fields.2.1 call.alone⟩
        have flagOut := regs'.2 22 (by decide) (by decide) (by decide) (by decide)
        have clear : scope[22].get 1=0 := by rw [flagOut,flag,df]; exact h.clear
        rcases reply with ⟨err,rawEq,eq⟩|⟨rawEq,desc,others,install⟩
        · have bad := rawEq ▸ Musl.errorResult_result err
          obtain ⟨norm,footer,_,away⟩ := geom h.layout h.errno r mem
          obtain ⟨o,path_,abi,zero,frame,errno⟩ := denied r norm (ax ▸ bad) footer h.ret away
          refine CallsSegment.mono (n:=30) ?_ (by omega)
          apply CallReturn.segment path_ rfl s noTimer (fun loc => loc "fopen" _ 5 _ lookup rfl)
          intro x ending
          apply CallsEnd.of_returnThread (rs:=[event]) ending
          · have entry : Thread.enter image "fopen" 5 scope z.machine.external [] =
                some (block 5 Fn.fopen.b5 scope z.machine.external []) := by rw [Thread.enter_of_func lookup]; rfl
            have flag := Direction.within (by decide) entry path_
            exact ⟨abi,.denied rec_ bad ax r zero frame (ax ▸ errno) (flag ▸ clear)⟩
          · simp [event,callsObserved]
        · have number : rawValue=fd a.token := by rw [rawEq]; cases a.token <;> rfl
          have opened : DescriptorIs k a.kind.fd (.file a.inode) := by
            have id : a.kind.fd=(if a.token then 4 else 3) := by cases tag : a.token <;> simp [Context.kind,tag,FileKind.fd]
            rw [id]; exact desc
          exact accepted obs base s wrap bound h r mem (number ▸ rec_) clear (ax.trans number) noTimer tasks
            (phaseDescriptor resume.store kcur opened)
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) path site).mono (by omega)

theorem contract {tid} (malloc : SatisfiesCalls image "malloc" (Fdopen.allocator tid)) :
    SatisfiesCalls image "fopen" (spec tid) := by
  intro limit
  obtain ⟨n,run⟩ := malloc limit
  exact ⟨n+328+354,budget (Fdopen.budget run)⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
