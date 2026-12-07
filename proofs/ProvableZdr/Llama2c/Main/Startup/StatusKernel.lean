import ProvableZdr.Llama2c.Main.Startup.StatusStep

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Machine LinuxUserProofs.Syscall

theorem runningRel {t : Thread KernelData} {x : LinuxUserProofs.VM.State Img.image} {tid}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t) : ThreadRel Img.instrs 0 t x.machine := by
  obtain ⟨task, found, user⟩ := hr.user
  have store := ((ag.tasks tid _ hr.position).user found user).2.2.2.2.2
  have h := ag.instrRel hr.current hr.position found user
  rw [Thread.withStore_eq_self store] at h
  exact ⟨h.boundary.congr (by rw [install_rip]; rfl) (fun r => (Reg.read_install r _ default).symm),
    h.store, ⟨h.user, fun _ _ => ReadyMidRepAt.of_inputs h.ready, h.rep, h.fsgs⟩, h.code⟩

/-- A VM run accepted at an ordinary startup instruction preserves x87 status
    in the actual engine outcome. -/
theorem runNext {x y : LinuxUserProofs.VM.State Img.image} {tid t u inputs}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t) (fr : Frames t.fn)
    (next : t.step Img.image = .next u) (run : (linuxUserVM Img.image Img.instrs.knows).step x (.run inputs) = .next y []) :
    y.machine.FP87_Status = x.machine.FP87_Status := by
  obtain ⟨v, physical, status⟩ := ordinary (runningRel ag hr) fr (by simp [next]) (by simp [next]) inputs
  rw [(step_next run).1] at physical
  injection physical with equal
  exact equal ▸ status

/-- The two-byte SYSCALL instruction saves the running context at the actual
    engine step, even for registers absent from the lifted syscall arguments. -/
theorem runSyscall {x y : LinuxUserProofs.VM.State Img.image} {tid t args m f F site cont stack inputs}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid t)
    (hs : t.step Img.image = .kernel args m (.block f site cont stack)) (siteOk : SysCall Img.image f F site cont)
    (run : (linuxUserVM Img.image Img.instrs.knows).step x (.run inputs) = .next y []) :
    y.machine.FP87_Status = x.machine.FP87_Status := by
  obtain ⟨task,ht,hu⟩ := hr.user
  obtain ⟨_,_,_,bound,_,store⟩ := (ag.tasks tid _ hr.position).user ht hu
  have selection : f = t.fn ∧ site = t.label := by
    rcases Thread.step_kernel hs with ⟨_,eq⟩ | ⟨_,eq,_⟩
    · cases eq; exact ⟨rfl,rfl⟩
    · cases eq
  obtain ⟨rfl,rfl⟩ := selection
  obtain ⟨body,block,calls⟩ := siteOk.block.callsSys
  have hat : ThreadAt Img.instrs 0 t ((ThreadContext.capture x.machine).install default) := bound
  have sys := hat.kernel_sys_code hs (hat.callsSys_body siteOk.func block calls)
  rw [install_rip] at sys
  have actual := ag.run_syscall hr.current hr.position ht hu (Thread.withStore_eq_self store ▸ hs) sys inputs
  have eq := (X86Proofs.StepResult.next.inj (run.symm.trans actual.1)).1
  exact (congrArg (fun z : LinuxUserProofs.VM.State Img.image => z.machine.FP87_Status) eq).trans rfl

variable {x y : LinuxUserProofs.VM.State Img.image} {tid f site cont stack regs F body a}
variable (ag : Agrees Img.instrs.lifting x) (hp : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external) (kvm : x.machine.external.allKvmReferenced = true)
    (fn : Img.image.func f = some F) (block : F.blocks cont = some body)
    (addr : Img.image.blockAddr f cont = some a) (handler : ¬HandlerAt x.machine.external tid a)
    (reply : (linuxUserVM Img.image Img.instrs.knows).step x (.reply []) = .next y [])

include ag hp quiet kvm fn block addr handler reply

/-- ARCH_SET_FS installs the saved context with FS updated. -/
theorem archReply (num : callNumber regs = Syscalls.ArchPrctl.number)
    (fs : (callArguments regs).arg1.setWidth 32 = Syscalls.ArchPrctl.ARCH_SET_FS)
    (low : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize) :
    y.machine.FP87_Status = x.machine.FP87_Status := by
  obtain ⟨task,e,ht,ph,hn,ha,contOk⟩ := hp.entry
  have q := quiet.task hp.current ht
  have pc := Option.some.inj (addr.symm.trans (contOk 0).1)
  have actual := ag.reply_archPrctl hp.current hp.position ht ph q.filters q.signals q.notify kvm
    (hn.trans num) (ha ▸ fs) (ha ▸ low) (contOk 0).1 (contOk 0).2.1 fn block (pc ▸ handler)
  have same := (X86Proofs.StepResult.next.inj (reply.symm.trans actual.1)).1
  refine (congrArg (fun z : LinuxUserProofs.VM.State Img.image => z.machine.FP87_Status) same).trans ?_
  exact congrArg ThreadContext.FP87_Status (hp.held task e ht ph).1.symm

/-- SET_TID_ADDRESS installs the saved context with the TID in RAX. -/
theorem tidReply (num : callNumber regs = Syscalls.SetTidAddress.number) (tidLimit : tid.val ≤ pidMaxLimit) :
    y.machine.FP87_Status = x.machine.FP87_Status := by
  obtain ⟨task,e,ht,ph,hn,_,contOk⟩ := hp.entry
  have q := quiet.task hp.current ht
  have pc := Option.some.inj (addr.symm.trans (contOk (BitVec.ofNat 64 tid.val)).1)
  have actual := ag.reply_setTidAddress hp.current hp.position ht ph q.filters q.signals q.notify kvm
    (hn.trans num) tidLimit (contOk _).1 (contOk _).2.1 fn block (pc ▸ handler)
  have same := (X86Proofs.StepResult.next.inj (reply.symm.trans actual.1)).1
  refine (congrArg (fun z : LinuxUserProofs.VM.State Img.image => z.machine.FP87_Status) same).trans ?_
  exact congrArg ThreadContext.FP87_Status (hp.held task e ht ph).1.symm

end ProvableZdr.Llama2c.Main.Startup.Status
