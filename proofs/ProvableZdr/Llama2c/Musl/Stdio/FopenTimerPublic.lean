import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerAccepted

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

private theorem openArgsId : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 4)) 55)[j] = j := by decide +kernel

private theorem expiredRoom {a b ptr token} (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih {room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _}

set_option maxRecDepth 8192 in
/-- Both release paths in the actual public fopen. Each accepted open error,
allocator result and cleanup reply has a return and a release-allowed trace. -/
theorem timerBudget {tid limit n} (wrap : CallsBudgetAt image "__fdopen" (Fdopen.timerSpec tid) limit n) :
    CallsBudgetAt image "fopen" (timerSpec tid) limit (n+354) := by
  intro a v m bound pre s
  obtain ⟨⟨rfl,rfl⟩,current,h⟩ := pre
  obtain ⟨t,w,raw,ent,⟨cost,cap,path⟩,sys,req,df⟩ := request h.layout s
  refine ⟨t,ent,?_⟩
  intro K L thread cur alone α obs base
  have same := Option.some.inj (cur.symm.trans current); subst thread
  have held := save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  obtain ⟨b,stored⟩ := held.eq
  have init : input a.caller={a.caller.mem with backing:=b} := stored
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image (timerSpec tid) a s tid obs base) ((n+42)+2)
      base (block 4 Fn.fopen.b4 w (input a.caller) s) := by
    apply CallsInvariant.inlineSyscall openSite (·=raw)
    · intro k expired
      refine ⟨_,rfl,?_⟩
      change (block 4 Fn.fopen.b4 w k s).step image = _
      have same : ∀ (m : KernelData), (block 4 Fn.fopen.b4 w m s).step image =
          .kernel w m (.block "fopen" 4 5 s) := by
        intro m
        apply KernelStep.instruction openSite
        rw [Thread.blockStep_enter lookup,Fn.fopen.b4_eval,Thread.transfer_call_sys]
        congr 1
        change w.select (RegMap.args (entryMap (Fn.fopen.live 4)) 55) = w
        apply Vector.ext; intro i hi
        simp only [Values.getElem_select]
        exact congrArg (fun j : Fin Reg.count => w[j]) (openArgsId ⟨i,hi⟩)
      cases (same _).symm.trans sys
      exact same k
    · intro args eq y regs k call
      subst args
      have expired : TimersExpired (input a.caller) k := call.ready
      have before := call.phase.current.symm.trans call.pending.current
      have phase := call.phase
      obtain ⟨env⟩ := h.resources
      obtain ⟨readyRoom⟩ := expiredRoom expired env
      obtain ⟨room⟩ := kernelPhase readyRoom phase before
      have fs : y.machine.external.fileSystem = a.caller.mem.fileSystem := by
        have same := congrArg KernelData.fileSystem phase.eq_tasks
        rw [same, (expiredFileFrame expired).1, init]
      have quiet : Musl.CallsReady (input a.caller) := by
        rw [init]; exact ⟨h.quiet.quiet,⟨h.quiet.kvm.files,h.quiet.kvm.vms⟩,h.quiet.noHandler⟩
      have kernel := Musl.CallsReady.phase phase (Musl.CallsReady.expiryKeeps.along expired quiet)
      obtain ⟨live,flag⟩ := capture req call.number call.live
      obtain ⟨ready, rel⟩ := h.lookup _ _ fs live room
      have all_ := OpenLookup.every ready rel room.noKvm
      have some_ := OpenLookup.someReply ready rel room.noKvm profileCpu
      have convert {value dst} (p : OpenLookup.Reply y.machine.external a.inode value dst) :
          OpenEntry.Returned y.machine.external a.token a.checkpoint a.tokenizer value dst :=
        OpenLookup.descriptors p room.available
      have number : callNumber regs = Files.Open.number := live.number
      obtain ⟨progress,replies⟩ := everyOfReplies call.agrees call.pending call.alone
        (fun answers => by
          rw [number]
          rcases all_ answers profileCpu with fail | ⟨raw,dst,post,ran⟩
          · exact .inl fail
          · exact .inr ⟨_,_,convert post,ran⟩)
        (by obtain ⟨ans,raw,dst,post,ran⟩ := some_; exact ⟨ans,raw,dst,convert post,number ▸ ran⟩)
        kernel.quiet (kernel.noHandler _ _)
      refine ⟨progress,?_⟩
      intro answers z u step running
      rcases replies answers with reject|⟨rawValue,k,reply,scope,state,regs',resume⟩
      · rw [reject] at step; contradiction
      · cases resume.step.symm.trans step
        have threadEq := running.thread_eq resume.running; subst u
        let event : Event := (y.machine,.reply answers)
        have recorded : Completed tid 2 (word a.caller.args 7) rawValue event := by
          rcases all_ answers profileCpu with ⟨err, bad⟩ | ⟨value, dst, outcome, ran⟩
          · rw [←number] at bad
            have reject := call.pending.reply_input (K:=K) kernel.quiet bad
            rw [resume.step] at reject; contradiction
          · have effect := convert outcome
            have mem := memory effect
            rw [←number] at ran
            obtain ⟨_,_,regsOut,res⟩ := call.pending.reply_memory_ok call.agrees kernel.quiet rfl ran
              ⟨mem.1,mem.2.1,mem.2.2.1,CodeKept.of_backing mem.2.2.2.1⟩ mem.2.2.2.2.1 effect.noRestart lookup (by rfl) openAddr (kernel.noHandler _ _)
            cases resumeValue res resume regsOut regs'
            have cpu := OpenLookup.cpu ready rel room.noKvm answers {} profileCpu
            rw [←number] at cpu
            have rec_ := packetRecord call.pending kernel.quiet ran (cpu.trans ran) resume.step
              (by rw [live.number]; exact openRecord live call.pending room answers)
            rw [live.number,live.path] at rec_; exact rec_
        have rec_ : TimerReply a tid event rawValue z.machine.external :=
          ⟨recorded,⟨_,expired,phase⟩,call.pending.current,⟨k,reply,resume.store⟩⟩
        have mem : ReplyMemory a.caller z.machine.external := by
          have after_ := resume.store.memory ((memory reply).1.trans call.pending.current)
          have entered := phase.memory before
          exact ⟨after_.1.trans ((memory reply).2.2.2.2.2.trans (entered.1.trans expired.memory.1)),
            after_.2.trans ((memory reply).2.2.2.1.trans (entered.2.trans expired.memory.2.1))⟩
        have r := savedOnReply live regs'
        have ax : word scope 0=rawValue := congrArg (Value.get 64) regs'.1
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
          apply CallReturn.segmentReturning path_ rfl s (fun loc => loc "fopen" _ 5 _ lookup rfl)
          intro x actual history ending
          apply CallsEnd.of_returnThread (rs:=[event]) ending
          · have entry : Thread.enter image "fopen" 5 scope z.machine.external [] =
                some (block 5 Fn.fopen.b5 scope z.machine.external []) := by rw [Thread.enter_of_func lookup]; rfl
            have flag := Direction.within (by decide) entry path_
            exact ⟨abi, flag ▸ clear, .denied rec_ bad ax r zero frame (ax ▸ errno) history⟩
          · simp [event,callsObserved]
        · have number : rawValue=fd a.token := by rw [rawEq]; cases a.token <;> rfl
          have opened : DescriptorIs k a.kind.fd (.file a.inode) := by
            have id : a.kind.fd=(if a.token then 4 else 3) := by cases tag : a.token <;> simp [Context.kind,tag,FileKind.fd]
            rw [id]; exact desc
          exact timerAccepted obs base s wrap bound h r mem (number ▸ rec_) clear (ax.trans number) tasks
            (phaseDescriptor resume.store kcur opened)
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) path site).mono (by omega)

theorem timerContract {tid} (malloc : SatisfiesCalls image "malloc" (Fdopen.allocator tid)) :
    SatisfiesCalls image "fopen" (timerSpec tid) := by
  intro limit
  obtain ⟨n,run⟩ := malloc limit
  exact ⟨n+328+354,timerBudget (Fdopen.timerBudget run)⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
