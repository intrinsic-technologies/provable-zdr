import ProvableZdr.Llama2c.Main.StartupLegs.InitState

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Concrete

/-- Kernel projections for the two task updates used by musl's TLS initializer. -/
structure TaskTransport (l : Launch) : Prop where
  phase : ∀ {s z}, KernelFacts l s → s.external.current = some l.tid →
    PhaseChanged s.external z.external l.tid → KernelFacts l z
  clear : ∀ {s z ptr}, KernelFacts l s → s.external.current = some l.tid →
    ClearChildTidSet s.external z.external l.tid ptr → KernelFacts l z

theorem Physical.phase {l : Launch} (K : TaskTransport l) {s z : KernelState}
    (h : Physical l s) (cur : s.external.current = some l.tid)
    (effect : PhaseChanged s.external z.external l.tid) (active : BuildTokenizerSampler.UserOrSyscall z l.tid) : Physical l z := by
  have kernel := K.phase h.kernel cur effect
  obtain ⟨t,p,ht,_,_,eq⟩ := effect
  obtain ⟨a,ha,act⟩ := active
  rw [eq,task?_setTask,ite_eq_left rfl] at ha
  cases ha
  exact h.taskView cur ht eq act kernel

theorem Physical.reply {l : Launch} (K : TaskTransport l) {x y name F site cont frames regs answers u}
    (p : Physical l x.machine) (ag : Agrees Img.instrs.lifting x)
    (hp : PendingCall x l.tid name site cont frames regs)
    (fn : Img.image.func name = some F) (block : ∃ b, F.blocks cont = some b)
    (addr : ∃ a, Img.image.blockAddr name cont = some a)
    (valid : tlsReply (x.machine,.reply answers))
    (go : Status.vm.step x (.reply answers) = .next y []) (run : Running y l.tid u) : Physical l y.machine := by
  obtain ⟨empty,kind⟩ := valid
  cases empty
  obtain ⟨a,address⟩ := addr
  obtain ⟨b,body⟩ := block
  obtain ⟨t,ht,usr⟩ := run.user
  have active : BuildTokenizerSampler.UserOrSyscall y.machine l.tid := ⟨t,ht,.inl usr⟩
  have ready := p.heapSys.ready
  rcases kind with arch | setTid
  · obtain ⟨number,cmd,pointer⟩ := pendingRegisters hp arch
    have fs : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by rw [cmd]; rfl
    have low : (callArguments regs).arg2.toNat < Memory.Range.taskSize := by rw [pointer]; decide
    obtain ⟨_,_,_,change,_,ret⟩ := hp.reply_archPrctl ag ready.quiet number fs low ready.kvm.allKvmReferenced
      fn body address (ready.noHandler l.tid a)
    obtain rfl := (StepResult.next.inj (ret.step.symm.trans go)).1
    exact p.phase K hp.current (change.trans ret.store) active
  · obtain ⟨number,_⟩ := pendingRegisters hp setTid
    obtain ⟨m,_,_,change,_,ret⟩ := hp.reply_setTidAddress ag ready.quiet number ready.kvm.allKvmReferenced
      (Nat.le_of_lt l.ok.child.2.1) fn body address (ready.noHandler l.tid a)
    have middle : Physical l {x.machine with external := m} := by
      have kernel := K.clear (z:={x.machine with external := m}) p.kernel hp.current change
      obtain ⟨old,found,eq⟩ := change
      obtain ⟨task,e,selected,phase,_⟩ := hp.entry
      obtain rfl := Option.some.inj (selected.symm.trans found)
      exact p.taskView hp.current found eq (.inr ⟨e,phase⟩) kernel
    obtain rfl := (StepResult.next.inj (ret.step.symm.trans go)).1
    exact middle.phase K (change.current.trans hp.current) ret.store active

end ProvableZdr.Llama2c.Composition.Startup
