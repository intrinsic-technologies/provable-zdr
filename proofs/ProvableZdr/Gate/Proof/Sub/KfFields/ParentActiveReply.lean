import ProvableZdr.Gate.Proof.Sub.KfFields.ParentConnect
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentWriteReply
import ProvableZdr.Gate.Proof.Machine.ReplyDescriptors

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.KernelStop

private theorem of_clear {k : KernelData} (clear : ∀ t e, k.task? pid1 = some t → Coverage.Carries t.phase e → False) :
    OwnsWait k := by
  rintro t e it row (recv | send) <;> apply False.elim <;> apply clear t e row
  · exact .inr (.inl ⟨_,recv⟩)
  · exact .inr (.inl ⟨_,send⟩)

theorem clear_return {s u es v} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns v) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    ∀ t e, u.external.task? pid1 = some t → Coverage.Carries t.phase e → False := by
  intro t e found carried
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  -- `completeSyscall`: a returned restart code is one of two gaps.
  split at step
  · exact absurd step LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at step
  | some c =>
    simp only [pending] at step
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c (Engine.returnFromSyscall c.entry v)
    obtain ⟨prev, was, kept⟩ := (Coverage.Kept.default_delivery live step).saved t found
    change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some prev at was
    rw [task?_setTask] at was
    simp only [ite_true, Option.some.injEq] at was
    subst prev
    rcases carried.of_kept kept with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem clear_exit {s u es} {r : Syscalls.Result} (out : r.outcome = .exits)
    (step : Engine.completeSyscall P s pid1 r = .next u es) :
    ∀ t e, u.external.task? pid1 = some t → Coverage.Carries t.phase e → False := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i accepted
  cases step
  intro t e found carried
  rcases carried with ph | ⟨_, ph⟩ | ⟨_, ph⟩ <;> simp [found, Task.exitWork, ph] at accepted

theorem wait_entry {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) {t e reason} (row : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked e reason) (step : Engine.step P s (.reply answers) = .next u es) : e = call.entry := by
  obtain ⟨_,was,ph⟩ := pendingSyscall_lookup call
  obtain ⟨b,prior,kept | ⟨_,parked⟩⟩ := (Pid1Phase.reply inv mi step).task t row
  · cases Option.some.inj (was.symm.trans prior)
    rcases (show Coverage.Carries t.phase e from .inr (.inl ⟨_,phase⟩)).of_kept kept with
      eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [ph] at eq <;> cases eq <;> rfl
  · cases phase.symm.trans parked

private theorem blocked_other {h s w u es answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (otherRead : Engine.syscallNumber call.entry.context ≠ 0) (otherWrite : Engine.syscallNumber call.entry.context ≠ 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (step : Engine.step P s (.reply answers) = .next u es) :
    OwnsWait u.external := by
  rintro t e it row (recv | send)
  case inr =>
    have nr := (Pid1Phase.reply_send inv mi step) e it ⟨t,row,send⟩
    rw [wait_entry inv mi call row send step] at nr
    exact (otherWrite (BitVec.eq_of_toNat_eq nr)).elim
  exfalso
  have noRecv {shape : Wait → Prop} (raw : ∃ tid t e w, r.kernel.current = some tid ∧ r.kernel.task? tid = some t ∧
      t.phase = .blocked e w ∧ shape w) (bad : ¬shape (.socket (.vsock (.receive it)))) : False := by
    obtain ⟨b,entry,wait,found,phase,formed⟩ := completed_park blocked raw done_
    cases Option.some.inj (row.symm.trans found)
    cases (Task.Phase.blocked.inj (recv.symm.trans phase)).2
    exact bad formed
  obtain ⟨cur,was,ph⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending was ph
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.BlockedReply ProvableZdr.Gate.Proof.BlockEntry.dispatch_cases)
      _ regs.1.allowed with numbers | ⟨op,lookup⟩
  · rcases numbers with rd | wr | io | pa | co | wt | si | sl
    · exact otherRead rd
    · exact otherWrite wr
    · exact BlockEntry.ioctl (ChildCases.ioctlSite mi call io) (io ▸ ran) blocked
    · have update := (KernelFrame.pause_kernel call (pa ▸ ran)).1
      apply noRecv (shape := (· = .pause)) _ (by intro h; cases h)
      rw [update]
      exact ⟨pid1,{call.task with phase := .blocked call.entry .pause},call.entry,.pause,cur,by simp [task?_setTask],rfl,rfl⟩
    · exact noRecv (connect_parks mi.sockets (co ▸ ran) blocked) (by rintro ⟨_,eq⟩; cases eq)
    · exact noRecv (wait4_reply_operands call wt (wt ▸ ran) blocked) (fun h => otherRead h.1)
    · exact BlockEntry.kill (si ▸ ran) blocked
    · exact noRecv (sleep_reply_operands call sl (sl ▸ ran) blocked) (fun h => otherRead h.1)
  · obtain ⟨_,_,_,_,_,out,_⟩ := Files.dispatch_return lookup ran
    cases blocked.symm.trans out

/-- Every accepted syscall reply to PID 1 supplies the call descriptors, and
any newly blocked VSOCK transfer resolves in PID 1's own descriptor table. -/
theorem active_reply {h s w u es answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u ∧ OwnsWait u.external := by
  have facts : Pid1OutstandingWrite u ∧ OwnsWait u.external := by
    obtain ⟨handled,noExec⟩ := Pid1Phase.handler_kept inv mi pending ran
    cases out : r.outcome with
    | returns v => exact ⟨.parent_return handled.2.1 out done_,of_clear (clear_return handled.2.1 out done_)⟩
    | exits => exact ⟨.parent_exit out done_,of_clear (clear_exit out done_)⟩
    | executes entry sp => exact (noExec rfl entry sp out).elim
    | restores ctx fp => exact (handled.2.2 ctx fp out).elim
    | blocked =>
      by_cases wr : Engine.syscallNumber call.entry.context = 1
      · exact write_reply inv mi call wr ran out done_ step
      refine ⟨.parent_nonwrite inv mi call wr step,?_⟩
      by_cases rd : Engine.syscallNumber call.entry.context = 0
      · exact read_reply mi call rd ran out done_
      · exact blocked_other inv mi call rd wr ran out done_ step
  refine ⟨⟨facts.1,fun n => ⟨Pid1NsmIoctlCore.reply inv mi step,?_⟩,ForkPipeStatuses.reply inv mi step⟩,facts.2⟩
  intro t e it row waiting
  obtain ⟨table,fd,desc,tabled,slot,id⟩ := facts.2 row waiting
  exact ⟨t.fileTable,table,fd,desc,tabled,slot,id⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
