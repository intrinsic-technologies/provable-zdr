import LinuxUserProofs.VM.CallSteps

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev rsp (s : KernelState) := (LinuxUser.Machine.ThreadContext.capture s).get .rsp

/-- The physical RSP at an instruction or syscall boundary is the entry RSP
    minus a nonwrapping displacement. -/
structure AtDepth (entry : BitVec 64) (depth : Nat) (s : KernelState) : Prop where
  address : rsp s = entry - BitVec.ofNat 64 depth
  room : depth ≤ entry.toNat

theorem AtDepth.start (s : KernelState) : AtDepth (rsp s) 0 s := ⟨by simp, Nat.zero_le _⟩

theorem AtDepth.le {entry depth s} (h : AtDepth entry depth s) : (rsp s).toNat ≤ entry.toNat := by
  have fits := h.room
  rw [h.address, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits entry.isLt)]
    exact fits)]
  omega

theorem AtDepth.ne_popped {entry depth s} (h : AtDepth entry depth s) (low : entry.toNat+8 < 2^64) :
    rsp s ≠ entry+8 := by
  intro eqn
  have le := h.le
  rw [eqn,BitVec.toNat_add] at le
  change (entry.toNat+8) % 2^64 ≤ entry.toNat at le
  rw [Nat.mod_eq_of_lt low] at le
  omega

/-- A syscall instruction saves RSP in the pending task even while the
    physical RIP names the kernel entry. -/
theorem AtDepth.syscall {entry depth s} (h : AtDepth entry depth s) (tid : Tid) (task : Task)
    (bits : List Bool) : AtDepth entry depth (Syscall.pending s tid task bits) := by
  refine ⟨?_,h.room⟩
  apply Eq.trans _ h.address
  change (Syscall.afterSyscall (attemptState s bits)).GPR[4] = s.GPR[4]
  rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]

private theorem completed_rsp (e : SyscallEntry) (v : BitVec 64) :
    (e.complete v).get .rsp = e.context.get .rsp := by
  change (Vector.set e.context.GPR 0 v (by decide))[4] = e.context.GPR[4]
  rw [Vector.getElem_set_ne _ _ (by decide)]

/-- The pending task and the resume registers name exactly the same stack
    pointer, including at any accepted timer expiry before the reply. -/
theorem pending_rsp {img : Image KernelData} {x : LinuxUserProofs.VM.State img} {tid f site cont stack v}
    (pend : PendingCall x tid f site cont stack v) : rsp x.machine = v[4].get 64 := by
  obtain ⟨task,e,found,phase,_,_,complete⟩ := pend.entry
  have held := (pend.held task e found phase).1
  have regs := (complete 0).2.2
  have kept := congrArg (Value.get 64) (regs.2 4 (by decide) (by decide) (by decide) (by decide))
  rw [rsp,held]
  rw [argsOf_get64 _ 4 (by decide)] at kept
  exact (completed_rsp e 0).symm.trans kept

/-- The SSA register at the running thread's actual boundary agrees with the
    physical RSP. The saved context can be read in any agreeing lifting. -/
theorem running_rsp {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x : LinuxUserProofs.VM.State img} {tid t i}
    (ag : Agrees L x) (running : Running x tid t) (live : (4,i) ∈ K t) :
    ∃ hi : i < t.cursor.size, rsp x.machine = t.cursor.scope[i].get 64 := by
  obtain ⟨task,found,user⟩ := running.user
  have stored := ((ag.tasks tid _ running.position).user found user).2.2.2.2.2
  have rel := ag.instrRel running.current running.position found user
  rw [Thread.withStore_eq_self stored] at rel
  obtain ⟨hi,cell⟩ := (L.resumes rel.boundary).2 4 i live
  exact ⟨hi,(congrArg (Value.get 64) cell).symm⟩

/-- The memory-syscall adapters retain the actual continuation's returned
    registers. Reading its live RSP and the pending call's held RSP closes
    the whole accepted reply edge. -/
theorem AtDepth.callReturns {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x z : LinuxUserProofs.VM.State img} {entry depth answers tid f site cont stack regs body raw k scope}
    (h : AtDepth entry depth x.machine) (pending : PendingCall x tid f site cont stack regs)
    (same : ReturnedRegs regs raw scope) (back : CallReturns L x answers tid f cont stack body k scope z)
    (live : (4,4) ∈ K ⟨f,cont,0,⟨scope,body,z.machine.external⟩,stack⟩) :
    AtDepth entry depth z.machine := by
  obtain ⟨_,now⟩ := running_rsp back.agrees back.running live
  have eqn := congrArg (Value.get 64) (same.2 4 (by decide) (by decide) (by decide) (by decide))
  exact ⟨now.trans (eqn.trans ((pending_rsp pending).symm.trans h.address)),h.room⟩

theorem AtDepth.reply {entry depth s} (h : AtDepth entry depth s) {e : SyscallEntry}
    (same : LinuxUser.Machine.ThreadContext.capture s = e.context) (raw : BitVec 64) (k : KernelData) :
    AtDepth entry depth (returned s e raw k) := by
  refine ⟨?_,h.room⟩
  apply Eq.trans _ h.address
  change (e.complete raw).get .rsp = (LinuxUser.Machine.ThreadContext.capture s).get .rsp
  rw [same]
  exact completed_rsp e raw

/-- Identify the actual successor of an accepted answer by its VM transition.
    This also works after expiries while the syscall was pending. -/
theorem AtDepth.replyReturns {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x y : LinuxUserProofs.VM.State img} {entry depth answers tid fn cont stack body task} {e : SyscallEntry} {raw k}
    (h : AtDepth entry depth x.machine) (captured : LinuxUser.Machine.ThreadContext.capture x.machine = e.context)
    (receipt : ReplyReturns L x answers tid fn cont stack body task e raw k)
    (go : (linuxUserVM img K).step x (.reply answers) = .next y []) : AtDepth entry depth y.machine := by
  have accepted := receipt.1
  change (linuxUserVM img K).step x (.reply answers) = _ at accepted
  rw [go] at accepted
  cases accepted
  exact h.reply captured _ _

theorem AtDepth.expired {img : Image KernelData} {x : LinuxUserProofs.VM.State img} {entry depth}
    (h : AtDepth entry depth x.machine) (file : OpenFileId) (state : Timerfd.State)
    (deadline : Deadline) (time : TimeState) :
    AtDepth entry depth (expiredState x file state deadline time).machine := ⟨h.address,h.room⟩

/-- Every accepted timer decision preserves the physical depth, including
    one that expires while stopped at the outer RET. -/
theorem AtDepth.trigger {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {x y : LinuxUserProofs.VM.State img} {entry depth file answers}
    (h : AtDepth entry depth x.machine) (ag : Agrees L x)
    (go : (linuxUserVM img K).step x (.trigger file answers) = .next y []) :
    AtDepth entry depth y.machine := by
  rcases ag.trigger_every file answers with reject | ⟨_,state,deadline,time,_,_,_,accepted,_⟩
  · rw [go] at reject
    cases reject
  · rw [go] at accepted
    cases accepted
    exact h.expired file state deadline time

end ProvableZdr.Mallocng.ScratchDepth.Interior
