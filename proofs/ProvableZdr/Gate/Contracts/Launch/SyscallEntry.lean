import ProvableZdr.Gate.Contracts.SyscallEffect
import ProvableZdr.Gate.Contracts.BootEntry
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

private theorem syscall_bytes {pc : BitVec 64} (site : pc = 0x400214 ∨ pc = 0x400328 ∨ pc = 0x400349 ∨ pc = 0x400295) :
    ∀ x ∈ codeRange pc [0x0f,0x05], x ∈ Img.code := by
  rcases site with rfl | rfl | rfl | rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x214 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x328 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x349 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

  · exact X86Proofs.Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) 0x295 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-- The selected PID 1 executes the actual 0F 05 in the fork, clock_gettime or clock_nanosleep wrapper.
Both instruction fetch and the syscall setup come from reached machine control. -/
private theorem measured_syscall_entry {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (site : s.RIP = 0x400214 ∨ s.RIP = 0x400328 ∨ s.RIP = 0x400349 ∨ s.RIP = 0x400295) (i : StepInputs) :
    ∃ task, s.external.task? pid1 = some task ∧
      Engine.step P s (.run i) = .next (Syscall.pending s pid1 task i.bits) [] := by
  have machine := inv.endpoint.refined.machine
  have lo : 0x400000 ≤ s.RIP.toNat := by rcases site with ip | ip | ip | ip <;> rw [ip] <;> decide
  have hi : s.RIP.toNat < 0x407000 := by rcases site with ip | ip | ip | ip <;> rw [ip] <;> decide
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rcases site with ip | ip | ip | ip <;> rw [ip] <;> decide
  have ready := (machine.gateAt active lo hi).ready single i
  have setup := machine.syscall active
  obtain ⟨ref,_,_⟩ := machine.user active
  have actual := TaskAt.lookup ref.toTaskAt
  have code := machine.fetch active (syscall_bytes site)
  have ⟨fetch,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have user : ∀ ph : Task.Phase, ph.isUser = true → ph = .user := by
    intro ph hu
    cases ph <;> first | rfl | contradiction
  exact ⟨ref.task, actual, Syscall.engineStep_syscall s pid1 ref.task i active.1 actual
    (user _ ref.user)
    ref.spacePresent ready setup.lstar setup.sce fetch low⟩

theorem launch_syscall_entry {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (site : s.RIP = 0x400214 ∨ s.RIP = 0x400328 ∨ s.RIP = 0x400349) (i : StepInputs) :
    ∃ task, s.external.task? pid1 = some task ∧
      Engine.step P s (.run i) = .next (Syscall.pending s pid1 task i.bits) [] := by
  apply measured_syscall_entry inv active _ i
  exact site.imp_right (fun rest => rest.imp_right Or.inl)

/-- Saving a non-wire, non-kill syscall in PID 1's task preserves its refinement. -/
theorem launch_syscall_refinement {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (site : s.RIP = 0x400214 ∨ s.RIP = 0x400328 ∨ s.RIP = 0x400349)
    (nr : (s.regValue .rax |>.setWidth 32).toNat ∈ [57,228,230]) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  obtain ⟨task, found, step⟩ := launch_syscall_entry inv active site i
  let entry := Syscall.entryOf (attemptState s i.bits)
  have saved : (Engine.syscallNumber entry.context).toNat = (s.regValue .rax |>.setWidth 32).toNat := by
    change ((((LinuxUser.Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64).toNat = _
    rw [Syscall.afterSyscall_rax]
    exact BitVec.toNat_setWidth_of_le (by decide)
  refine ⟨_, step, Successor.syscall_entry_other (entry := entry) inv hist active found step rfl ?_⟩
  rw [saved]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at nr ⊢
  omega

/-- Enter kill with the active child's process record and SIGKILL preserved
in the pending syscall arguments. -/
theorem kill_syscall_refinement {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (pc : s.RIP = 0x400295) (rax : s.regValue .rax = 62) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
  obtain ⟨task, found, step⟩ := measured_syscall_entry inv active (.inr (.inr (.inr pc))) i
  let entry := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s pid1 task i.bits
  have nr : (Engine.syscallNumber entry.context).toNat = 62 := by
    change ((((LinuxUser.Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64).toNat = _
    rw [Syscall.afterSyscall_rax]
    change (((s.regValue .rax).setWidth 32).setWidth 64).toNat = _
    rw [rax]; decide
  refine ⟨u,step,Successor.syscall_entry_with_target (entry := entry) inv hist active found step rfl ?_ ?_ ?_ ?_⟩
  · intro pause
    have := congrArg BitVec.toNat pause
    simp [pause] at nr
  · intro _
    obtain ⟨⟨idx,q,tid,a,b,c,child,lo,hi,arg,grp,proc,lookup,parent⟩,sig⟩ :=
      inv.endpoint.refined.kill.syscall active (by rw [pc]; rfl)
    have reg1 : (Engine.syscallArguments entry.context).arg1 = s.regValue .rdi := by
      change (Syscall.afterSyscall (attemptState s i.bits)).GPR[7] = s.GPR[7]
      rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
    have reg2 : (Engine.syscallArguments entry.context).arg2 = s.regValue .rsi := by
      change (Syscall.afterSyscall (attemptState s i.bits)).GPR[6] = s.GPR[6]
      rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
    have mon := (Successor.run_observations (h := h) (u := u) (i := i) active.1 rfl).2
    refine ⟨⟨idx,q,tid,mon ▸ a,mon ▸ b,mon ▸ c,child,lo,hi,reg1.trans arg,?_,proc,lookup,parent⟩,reg2.trans sig⟩
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    change (s.external.setTask pid1 {task with phase := .syscall entry}).signalGroup? tid = _
    unfold KernelData.signalGroup? at grp ⊢
    rw [task?_setTask]
    simp only [ite_eq_right ne]
    exact grp
  all_goals intro _ _ _ _ _ _ wire saved; omega

def LaunchSyscallSite (s : KernelState) : Prop :=
  (s.RIP = 0x400214 ∧ s.regValue .rax = 57) ∨
      (s.RIP = 0x400328 ∧ s.regValue .rax = 228) ∨
      (s.RIP = 0x400349 ∧ s.regValue .rax = 230) ∨
      (s.RIP = 0x400295 ∧ s.regValue .rax = 62)

/-- One-edge effect at the four launch and deadline syscall instructions, with
the call number loaded by the corresponding release wrapper. -/
theorem launch_syscall_effect {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (i : StepInputs)
    (wrapper : LaunchSyscallSite s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  unfold LaunchSyscallSite at wrapper
  have site := wrapper.imp And.left (Or.imp And.left (Or.imp And.left And.left))
  have hist : h ≠ [] := by
    cases inv.reached with
    | boot ok loaded =>
      rw [(GateContract.bootEntry ok loaded).1] at site
      rcases site with h | h | h | h <;> contradiction
    | snoc => simp
  obtain ⟨t, found, pending⟩ := measured_syscall_entry inv active site i
  suffices ref : ∃ u, Engine.step P s (.run i) = .next u [] ∧
      Reached installed (h ++ [⟨s,.run i,u,[]⟩]) u ∧ Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w by
    obtain ⟨u, step, _, refined⟩ := ref
    obtain rfl := (Step.Result.next.inj (step.symm.trans pending)).1
    exact ⟨_, pending, pending_syscall_effect inv hist active found i refined⟩
  rcases wrapper with fork | clock | sleep | kill
  · exact launch_syscall_refinement inv hist active (.inl fork.1) (by rw [fork.2]; decide) i
  · exact launch_syscall_refinement inv hist active (.inr (.inl clock.1)) (by rw [clock.2]; decide) i
  · exact launch_syscall_refinement inv hist active (.inr (.inr sleep.1)) (by rw [sleep.2]; decide) i
  · exact kill_syscall_refinement inv hist active kill.1 kill.2 i

end ProvableZdr.Gate.Proof
