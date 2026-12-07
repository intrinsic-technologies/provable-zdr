import ProvableZdr.Llama2c.Main.Startup.StatusPath
import ProvableZdr.Llama2c.Main.Startup.Returned

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl LinuxUser.Syscalls

def tlsReply (r : KernelState × Decision) : Prop :=
  r.2 = .reply [] ∧ (MadeCall r.1 ArchPrctl.number (fun a => a.arg1 = 0x1002 ∧ a.arg2 = 0x418078) ∨
    MadeCall r.1 SetTidAddress.number (fun a => a.arg1 = 0x4181b0))

theorem recorded {s c o rs} (h : Initialized s c o rs) : ∀ r ∈ rs, tlsReply r := by
  obtain ⟨a,b,rfl,arch,tid⟩ := h.calls
  intro r member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨rfl,.inl arch⟩
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl,.inr tid⟩

theorem pendingRegisters {x : MachineState} {tid f site cont stack regs n P}
    (hp : PendingCall x tid f site cont stack regs) (made : MadeCall x.machine n P) :
    callNumber regs = n ∧ P (callArguments regs) := by
  obtain ⟨t,ref,lookup,num,args⟩ := made
  obtain rfl : t = tid := Option.some.inj (ref.selected.symm.trans hp.current)
  obtain ⟨task,e,found,phase,hn,ha,_⟩ := hp.entry
  obtain ⟨other,look,_,entry⟩ := pendingSyscall?_of hp.current found phase
  rw [lookup] at look
  cases look
  rw [entry] at num args
  exact ⟨hn ▸ (syscallNumber_eq _).symm.trans num,ha ▸ args⟩

private theorem readyTid {k k' tid p} (set : ClearChildTidSet k k' tid p) (r : CallsReady k) : CallsReady k' :=
  ⟨set.currentQuiet r.quiet,set.noKvm r.kvm,fun t a h => r.noHandler t a (set.handlerAt.mp h)⟩

/-- Both real kernel returns re-enter their registered continuation in the
    initializer, retaining its caller frames and the processor status word. -/
theorem returned {x y : MachineState} {tid f F site cont stack regs ans u}
    (ag : Agrees Img.instrs.lifting x) (hp : PendingCall x tid f site cont stack regs) (ready : CallsReady x.machine.external)
    (fn : Img.image.func f = some F) (hb : ∃ b, F.blocks cont = some b) (ha : ∃ a, Img.image.blockAddr f cont = some a)
    (valid : tlsReply (x.machine,.reply ans)) (tidLimit : tid.val ≤ pidMaxLimit)
    (actual : vm.step x (.reply ans) = .next y []) (ru : Running y tid u) :
    CallsReady y.machine.external ∧ u.fn = f ∧ u.stack = stack ∧
      y.machine.external.openFiles = x.machine.external.openFiles ∧ y.machine.FP87_Status = x.machine.FP87_Status := by
  obtain ⟨empty,kind⟩ := valid
  cases empty
  obtain ⟨a,addr⟩ := ha
  obtain ⟨b,block⟩ := hb
  have finish {k scope' z} (r : CallsReady k) (ret : CallReturns Img.instrs.lifting x [] tid f cont stack b k scope' z) :
      CallsReady y.machine.external ∧ u.fn = f ∧ u.stack = stack ∧ y.machine.external.openFiles = k.openFiles := by
    have same := (StepResult.next.inj (ret.step.symm.trans actual)).1
    subst z
    have eq := Option.some.inj (ru.position.symm.trans ret.running.position)
    cases eq
    obtain ⟨_,_,_,_,_,store⟩ := ret.store
    exact ⟨CallsReady.phase ret.store r,rfl,rfl,store ▸ rfl⟩
  rcases kind with arch | tidCall
  · obtain ⟨num,cmd,base⟩ := pendingRegisters hp arch
    have fs : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by rw [cmd]; rfl
    have low : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize := by rw [base]; decide
    obtain ⟨_,_,_,phase,_,ret⟩ := hp.reply_archPrctl ag ready.quiet num fs low ready.kvm.allKvmReferenced
      fn block addr (ready.noHandler tid a)
    have resume := finish (CallsReady.phase phase ready) ret
    obtain ⟨_,_,_,_,_,store⟩ := phase
    exact ⟨resume.1,resume.2.1,resume.2.2.1,resume.2.2.2.trans (store ▸ rfl),archReply ag hp ready.quiet ready.kvm.allKvmReferenced fn block addr
      (ready.noHandler tid a) actual num fs low⟩
  · have ⟨num,_⟩ := pendingRegisters hp tidCall
    obtain ⟨_,_,_,set,_,ret⟩ := hp.reply_setTidAddress ag ready.quiet num ready.kvm.allKvmReferenced
      tidLimit fn block addr (ready.noHandler tid a)
    have resume := finish (readyTid set ready) ret
    obtain ⟨_,_,store⟩ := set
    exact ⟨resume.1,resume.2.1,resume.2.2.1,resume.2.2.2.trans (store ▸ rfl),tidReply ag hp ready.quiet ready.kvm.allKvmReferenced fn block addr
      (ready.noHandler tid a) actual num tidLimit⟩

/-- Every completed actual path identified by musl's two-reply postcondition
    preserves the entire processor x87 status, at every productive prefix. -/
theorem Path.status {tid x t y u rs} (walk : Path tid x t y u rs) (ready : CallsReady x.machine.external)
    (inside : Scope.inside t) (valid : ∀ r ∈ rs, tlsReply r) (tidLimit : tid.val ≤ pidMaxLimit) :
    y.machine.FP87_Status = x.machine.FP87_Status ∧ CallsReady y.machine.external ∧ Scope.inside u := by
  induction walk with
  | refl => exact ⟨rfl,ready,inside⟩
  | next ag hr hs actual running rest ih =>
    have boundary := runningRel ag hr
    have now := runNext ag hr (Scope.frames inside.1) hs actual
    have store := thread_step_store hs
    rw [boundary.store,(runningRel (ag.run Img.instrs.runRule actual) running).store] at store
    obtain ⟨later,endReady,endScope⟩ := ih
      (store ▸ ⟨ready.quiet,⟨ready.kvm.files,ready.kvm.vms⟩,ready.noHandler⟩)
      (Scope.next boundary.boundary inside hs) valid
    exact ⟨later.trans now,endReady,endScope⟩
  | call ag hr hs site actual phase pending reply running rest ih =>
    have boundary := (runningRel ag hr).boundary
    obtain ⟨a,_,cont⟩ := site.cont
    obtain ⟨ready',fn,stack,_,after⟩ := returned (ag.run Img.instrs.runRule actual) pending (CallsReady.phase phase ready)
      site.func (Scope.pendingBlock boundary inside hs site.func) ⟨_,cont⟩
      (valid _ (.head _)) tidLimit reply running
    have inside' : Scope.inside _ := ⟨fn ▸ (Scope.pending boundary inside hs).1,stack ▸ (Scope.pending boundary inside hs).2⟩
    obtain ⟨later,endReady,endScope⟩ := ih ready' inside' (fun r mem => valid r (.tail _ mem))
    exact ⟨(later.trans after).trans (runSyscall ag hr hs site actual),endReady,endScope⟩

end ProvableZdr.Llama2c.Main.Startup.Status
