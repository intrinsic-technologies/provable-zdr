import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.VsockSendProtocols

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk
open LinuxUser.Syscalls.Socket

/-- A scalar return parks or interrupts the retried task. Both phases release its wait. -/
theorem Kept.recorded {k u : KernelData} {wait entry out} (record : Resume.Recorded wait entry k out u) : Kept k u := by
  cases record with
  | returns tid task value sel row =>
    apply Kept.set
    intro f held
    cases err : Errno.restartCode? value <;> simp [Resume.returnedTask,err,Task.heldWait] at held
  | blocked | exits => exact .refl _

private def ConnectBody (base : KernelData) (tid : Tid) (k : KernelData) : Prop :=
  Kept base k ∧ k.current = some tid ∧ OnlyVsockSockets k

private theorem connectBody {base : KernelData} {tid file} (was : Holds base tid file) (intr : Bool) :
    Files.WriteActions.KernelKeeps (ConnectBody base tid) (Vsock.resumeConnect file intr) := by
  let R := ConnectBody base tid
  have read {α : Type} {act : SysM α} (r : Reads act) : Files.WriteActions.KernelKeeps R act :=
    fun h ran => r ran ▸ h
  have held : Reads ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
    unfold heldSocket
    repeat' reads_step
    all_goals rintro _ _ _ ⟨⟩; rfl
  have setState (id : SocketId) (st : LinuxUser.Socket.VsockState) : Files.WriteActions.KernelKeeps R
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    intro c last v h ran
    have proto := Files.PreservesProtocols.setState id st h.2.2 ran
    cases ran
    exact ⟨h.1.trans (Kept.tables rfl),h.2.1,proto⟩
  have block : Files.WriteActions.KernelKeeps R (Syscalls.block (.socket (.vsock (.connect file)))) := by
    intro c last v h ran
    obtain ⟨_,i,t,e,sel,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
    cases Option.some.inj (sel.symm.trans h.2.1)
    rw [eq]
    refine ⟨?_,h.2.1,h.2.2⟩
    rintro id f ⟨new,look,holds⟩
    rw [task?_setTask] at look
    split at look
    · rename_i same
      subst id
      cases look
      cases holds
      exact was
    · exact h.1 _ _ ⟨new,look,holds⟩
  unfold Vsock.resumeConnect
  repeat' (try dsimp only) <;> first
    | with_reducible exact read held
    | with_reducible apply setState
    | with_reducible exact block
    | with_reducible exact read Walk.Reads.task
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible apply Files.WriteActions.KernelKeeps.branch
    | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
    | split

/-- A connect retry can reblock only the original owner on the original file.
Recording its outcome, restoring the caller and releasing references preserve that fact. -/
theorem Kept.connectTrace {k u : KernelData} {tid t e file} (sockets : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e (.socket (.vsock (.connect file))))
    (trace : Resume.RetryTrace k u tid t e (.socket (.vsock (.connect file)))) : Kept k u := by
  cases trace with
  | @intro op c mid out committed es chosen source ran record release =>
    let begin_ := Resume.started k tid t e
    have start : ConnectBody k tid begin_ :=
      ⟨(Kept.tables (k := k) (u := {k with current := some tid}) rfl).trans
        (Kept.set (fun _ held => by cases held)),rfl,sockets⟩
    have was : Holds k tid file := ⟨t,row,by simp [Task.heldWait,phase]⟩
    have body : Files.WriteActions.KernelKeeps (ConnectBody k tid) op := by
      cases chosen with
      | interrupt pick => cases pick; exact connectBody was true
      | retry pick => cases pick; exact connectBody was false
      | signal pick => cases pick
    have acted := body (source ▸ start) ran
    have recorded := acted.1.trans (Kept.recorded record)
    have protocols : OnlyVsockSockets committed := by cases record <;> exact acted.2.2
    let final := {committed with current := Resume.restoredSelection k committed out}
    have quiet := Resume.releaseMany (k := final) (.inl protocols) release
    exact recorded.trans ((Kept.tables (k := committed) (u := final) rfl).trans (Kept.tables quiet.tasks))

/-- Lift the actual retry trace through speculative stack growth and the driver's
completion sweep. Both operations preserve the tasks carrying a wait. -/
theorem Kept.resume_of_trace {s u : KernelState} {tid t e wait answers es} (mi : MachineInv s)
    (found : s.external.task? tid = some t) (phase : t.phase = .blocked e wait)
    (handle : ∀ {k v}, Files.DeliveryReady k → OnlyVsockSockets k → k.task? tid = some t →
      Resume.RetryTrace k v tid t e wait → Kept k v)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Kept s.external u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change Kept s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ OnlyVsockSockets g) (Q := Kept k)
    _ _ ⟨.refl _,mi.sockets⟩ body
  · intro g id start count permissions kind held
    refine ⟨held.1.trans (Quiet.grow ..),?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · intro c last value held ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,acted,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,held.1.tasks]
    have live := (Handled.of_quiet held.1).ready ready
    obtain ⟨task,entry,reason,row,blocked,_,_,trace⟩ := Resume.resumeStep_trace live held.2
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) acted
    have same := Option.some.inj (row.symm.trans (lookup.trans found))
    subst task
    cases blocked.symm.trans phase
    have out := (Kept.tables held.1.tasks).trans (handle live held.2 row trace)
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
      cases fin
      exact out.trans (Kept.tables (Resume.Quiets.driver _ sweep).tasks)
    · cases tail
      exact out

theorem Kept.resumeConnect {s u : KernelState} {tid t e file answers es} (mi : MachineInv s)
    (found : s.external.task? tid = some t) (phase : t.phase = .blocked e (.socket (.vsock (.connect file))))
    (step : Engine.step P s (.resume tid answers) = .next u es) : Kept s.external u.external :=
  Kept.resume_of_trace mi found phase (fun _ net row trace => Kept.connectTrace net row phase trace) step

end ProvableZdr.Gate.Proof.VsockConnect
