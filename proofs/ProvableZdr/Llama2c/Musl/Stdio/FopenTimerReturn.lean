import ProvableZdr.Llama2c.Musl.Stdio.FopenRelease
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The nominal allocation outcome and expiry-adjusted physical fdopen RET
    agree on the outer footer, regular descriptor and ABI registers. -/
theorem fdopenTimerFrame {c a o tid rs} (outer : OuterWords c a) (ready : Fdopen.TimerReady a)
    (post : (Fdopen.timerSpec tid).post a o rs) :
    Footer c o.store ∧ Musl.CallsReady o.store ∧ DescriptorIs o.store a.kind.fd (.file a.inode) ∧
      a.caller.Returns o ∧ o.values[22].get 1 = 0 := by
  obtain ⟨mid, actual, expired, eq⟩ := post
  obtain ⟨footer, _, kernel⟩ := outer.afterTimer ready actual
  obtain ⟨table, entry, file, selected, fd, found, target⟩ := actual.2.2.1
  refine ⟨footer.ofMemory expired.memory.1 expired.memory.2.1,
    Musl.CallsReady.expiryKeeps.along expired kernel,
    ⟨table, entry, file, (expiredSelection expired).1.trans selected, fd,
      expiredRegular expired found target, target⟩, ?_, ?_⟩
  · change o.tag = _ ∧ _; rw [eq]; exact actual.1
  · exact (congrArg (fun z : Out => z.values[22].get 1) eq).trans actual.df

/-- The successful fdopen return continues through fopen's physical RET. -/
theorem openedTimerTail {K : Knows} {L : Lifting image K} {tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc a c inner m mid rs token} (stack : List (Frame KernelData)) (child : Child c inner m token)
    (same : a.caller = inner) (outer : OuterWords c a) (ready : Fdopen.TimerReady a)
    (post : (Fdopen.timerSpec tid).post a mid rs) (ret : c.Returnable) (ok : word mid.values 0 ≠ 0)
    (finish : ∀ o t, c.Returns o → word o.values 0 = word mid.values 0 →
      o.values[22].get 1 = 0 → TimersExpired mid.store o.store → ReturnThread image stack o t → Q acc t) :
    CallsSegment L tid obs Q 10 acc (block 11 Fn.fopen.b11 mid.values mid.store stack) := by
  obtain ⟨footer, _, _, abi, flag⟩ := fdopenTimerFrame outer ready post
  obtain ⟨o, done_, returned, result, store⟩ := fileReturn (child.regs (same ▸ abi)).1 footer ret ok
  have entry : Thread.enter image "fopen" 11 mid.values mid.store [] =
      some (block 11 Fn.fopen.b11 mid.values mid.store []) := by rw [Thread.enter_of_func lookup]; rfl
  have clear : o.values[22].get 1 = 0 := by rw [Direction.within (by decide) entry done_]; exact flag
  apply CallReturn.segmentReturning done_ rfl stack (fun loc => loc "fopen" _ 11 _ lookup rfl)
  intro t actual history popped
  exact finish {o with store := actual} t returned result clear (store ▸ history) popped

/-- The null fdopen result executes the close syscall before returning null.
    The three stores distinguish the child return, close entry and physical RET. -/
theorem failedTimerTail {K : Knows} {L : Lifting image K} {tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc a c inner m mid rs token} (stack : List (Frame KernelData)) (child : Child c inner m token)
    (same : a.caller = inner) (outer : OuterWords c a) (ready : Fdopen.TimerReady a)
    (number : a.kind.fd = (fd token).toNat)
    (post : (Fdopen.timerSpec tid).post a mid rs) (ret : c.Returnable) (zero : word mid.values 0 = 0)
    (finish : ∀ e start nominal o t, TimersExpired mid.store start →
      Completed tid 3 (fd token) 0 e → PhaseChanged start e.1.external tid →
      (∃ args k, args.arg1 = fd token ∧ CloseOutcome e.1.external args 0 k ∧ PhaseChanged k nominal tid) →
      nominal.currentFileTable? = e.1.external.currentFileTable?.map (·.erase (fd token).toNat) →
      c.Returns o → word o.values 0 = 0 → o.values[22].get 1 = 0 →
      TimersExpired nominal o.store → ReturnThread image stack o t → Q (acc ++ obs e.1 e.2) t) :
    CallsSegment L tid obs Q 15 acc (block 11 Fn.fopen.b11 mid.values mid.store stack) := by
  obtain ⟨footer, kernel, desc, abi, flag⟩ := fdopenTimerFrame outer ready post
  obtain ⟨r, bp⟩ := child.regs (same ▸ abi)
  obtain ⟨w, ⟨n, cost, path⟩, request, requestDF⟩ := closeRequest r bp zero stack
  have site : CallsSegment L tid obs Q (8+2) acc (block 17 Fn.fopen.b17 w mid.store stack) := by
    apply CallsInvariant.inlineSyscall closeSite (·=w)
    · intro k _; exact ⟨_,rfl,closeStep ..⟩
    · intro raw eq y regs k call
      subst raw
      have expired : TimersExpired mid.store k := call.ready
      have cur := call.phase.current.symm.trans call.pending.current
      have pre := Musl.CallsReady.phase call.phase (Musl.CallsReady.expiryKeeps.along expired kernel)
      have captured := request.captured call.number call.live
      obtain ⟨table, entry, file, selected, slot, found, target⟩ := desc
      have d : DescriptorIs k (fd token).toNat (.file a.inode) := number ▸
        ⟨table, entry, file, (expiredSelection expired).1.trans selected, slot, expiredRegular expired found target, target⟩
      have mem := call.phase.memory cur
      have frame := footer.ofMemory (mem.1.trans expired.memory.1) (mem.2.trans expired.memory.2.1)
      obtain ⟨every_, replies⟩ := cleanupEveryCount captured call.agrees call.pending call.alone
        (phaseDescriptor call.phase cur d) pre.kvm pre.quiet (pre.noHandler _ _) frame ret
      refine ⟨every_, ?_⟩
      intro answers z u step running
      rcases replies answers with reject | ⟨dst,scope,state,outcome,resume,erased,_,returnedDF,o,path_,returned,null_,store⟩
      · rw [reject] at step; contradiction
      · cases resume.step.symm.trans step
        obtain rfl := running.thread_eq resume.running
        have entry : Thread.enter image "fopen" 18 scope z.machine.external [] =
            some (block 18 Fn.fopen.b18 scope z.machine.external []) := by rw [Thread.enter_of_func lookup]; rfl
        have clear : o.values[22].get 1 = 0 := by
          rw [Direction.within (by decide) entry path_,returnedDF,call.live 22 (by decide) (by decide),requestDF]
          exact flag
        apply CallReturn.segmentReturning path_ rfl stack (fun loc => loc "fopen" _ 18 _ lookup rfl)
        intro t actual history popped
        exact finish (y.machine,.reply answers) k z.machine.external {o with store := actual} t
          expired (closeCompleted captured call.pending pre.quiet pre.kvm outcome resume) call.phase
          ⟨callArguments regs,dst,captured.arg,outcome,resume.store⟩ erased returned null_ clear (store ▸ history) popped
  exact (CallsInvariant.steps (fun loc => loc "fopen" _ 11 _ lookup rfl) path site).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
