import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Machine.ParentSocketRead

/-! A VSOCK send retry runs on behalf of PID 1. Track the selected task through the
handler, then recover its installed wait through recording and release. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d.SendCaller
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket Extra.KernelStop

/-- Before the retry issues another block its caller remains in the saved syscall. -/
structure Calling (k : KernelData) : Prop where
  global : k.hostFacts.nestedPidNamespace = .known false
  selected : k.current = some pid1
  task : ∃ t e, k.task? pid1 = some t ∧ t.process = .namespaceInit ∧ t.phase = .syscall e

abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps Calling op
local notation "Frames" => Keeps

def Reports (op : SysM Outcome) := ∀ {c l : Context} {out t e w},
  Calling c.kernel → op.run c = .ok (out,l) → l.kernel.task? pid1 = some t → t.phase = .blocked e w →
  l.kernel.current = some pid1 ∧ out = .blocked

theorem Reports.kept {op} (keeps : Frames op) : Reports op := by
  intro c l out t e w h ran hit blocked
  obtain ⟨old,_,look,_,pending⟩ := (keeps h ran).task
  cases Option.some.inj (hit.symm.trans look)
  rw [pending] at blocked
  contradiction

theorem Reports.seq {α} {op : SysM α} {f : α → SysM Outcome}
    (first : Frames op) (next : ∀ x, Reports (f x)) : Reports (op >>= f) := by
  intro c l o t e w h ran
  obtain ⟨x,m,a,b⟩ := Contracts.Attempt.run_bind_ok ran
  exact next x (first h a) b

theorem Reports.branch (c : Prop) [Decidable c] (a b : SysM Outcome)
    (yes : c → Reports a) (no : ¬c → Reports b) : Reports (if c then a else b) := by
  split <;> solve_by_elim

theorem Reports.block (w : Wait) : Reports (Syscalls.block w) := by
  intro c l out t e reason h ran _ _
  obtain ⟨rfl,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact ⟨h.selected,rfl⟩

theorem tables {k u : KernelData} (h : Calling k) (rows : u.tasks = k.tasks := by rfl)
    (cur : u.current = k.current := by rfl) (host : u.hostFacts = k.hostFacts := by rfl) : Calling u :=
  ⟨host ▸ h.global,cur.trans h.selected,by simpa only [KernelData.task?,rows] using h.task⟩

theorem read {α : Type} {op : SysM α} (reads : Reads op) : Frames op := fun h ran => reads ran ▸ h

theorem list {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Frames (f x a)) : Frames (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := Calling) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := Calling) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Frames (f i a)) : Frames (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact list _ z f each

scoped macro "boot_retry_caller" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Reports.block
  | with_reducible refine Reports.branch _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Reports.seq ?_ (fun _ => ?_)
  | with_reducible exact Reports.kept (Files.WriteActions.KernelKeeps.ret _)
  | with_reducible exact Reports.kept (Files.WriteActions.KernelKeeps.stop _)
  | with_reducible exact read Reads.getState
  | with_reducible exact read Reads.task
  | with_reducible exact read Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine list _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem signal (target : Tid) (receiver : Task) : Frames (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  unfold Tkill.send at ran
  obtain ⟨how,mid,prep,rest⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid how prep
  have initial : Calling mid.kernel := eq.symm ▸ h
  cases how with
  | dropped _ => cases rest; exact initial
  | queued info =>
    obtain ⟨_,next,queue,done_⟩ := run_bind_ok rest
    cases done_; cases queue
    obtain ⟨t,e,hit,group,phase⟩ := initial.task
    refine ⟨initial.global,initial.selected,?_⟩
    rw [task?_modifyTask]
    split
    · rename_i same
      subst target
      simpa only [hit,Option.map_some] using
        (show ∃ t' e', some ({t with pendingSignals := t.pendingSignals ++ [info]} : Task) = some t' ∧ t'.process = .namespaceInit ∧
          t'.phase = .syscall e' from ⟨_,e,rfl,group,phase⟩)
    · exact ⟨t,e,hit,group,phase⟩
  | fatal =>
    obtain ⟨caller,next,get,fatal⟩ := run_bind_ok rest
    obtain ⟨rfl,cur⟩ := run_getCurrentTask get
    obtain ⟨t,e,hit,group,_⟩ := initial.task
    have same : t = caller := by
      simpa only [KernelData.currentTask?,initial.selected,Option.bind_some,hit,Option.some.injEq] using cur
    subst caller
    change (Exit.fatal t.process _).run next = _ at fatal
    rw [group] at fatal
    unfold Exit.fatal at fatal
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,initial.global] at fatal
    contradiction

/-- Combine the wait actually installed by the body with recording and release. -/
theorem trace {g m : KernelData} {t e old new saved wait}
    {shape : Wait → Prop}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (checks : ∀ {body}, Resume.ChosenBody pid1 t e old body → Reports body ∧ WaitInstalled shape body)
    (trace : Resume.RetryTrace g m pid1 t e old)
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    shape wait := by
  obtain @⟨body,c,mid,out,committed,events,chosen,start,ran,recorded,released⟩ := trace
  have initial : Calling c.kernel := by
    rw [start]
    exact ⟨global,rfl,{t with phase := .syscall e},e,by simp [Resume.started,task?_setTask],init,rfl⟩
  have ⟨reports,installed⟩ := checks chosen
  have rows := tasks_after_release released
  rw [KernelData.task?,rows] at found
  dsimp only at found
  cases recorded with
  | blocked task entry reason cur phase =>
    obtain ⟨selected,_⟩ := reports initial ran found blocked
    obtain ⟨i,after,en,r,sel,row,ph,shape⟩ := installed ran
    cases Option.some.inj (selected.symm.trans sel)
    cases Option.some.inj (found.symm.trans row)
    cases ph.symm.trans blocked
    exact shape
  | exits => exact (by cases (reports initial ran found blocked).2)
  | returns i caller v sel row =>
    change ((_: KernelData).setTask i _).task? pid1 = some new at found
    rw [task?_setTask] at found
    split at found
    · cases found
      dsimp only [Resume.returnedTask] at blocked
      split at blocked <;> cases blocked
    · cases (reports initial ran found blocked).2

private theorem brokenPipe (n flags) : Frames (Stream.brokenPipe n flags) := by
  have current : Frames getCurrent := by apply read; unfold getCurrent; repeat' reads_step
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | boot_retry_caller

private theorem socketHeld (file : OpenFileId) : Frames ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  change Frames (Contracts.Wire.vsockHeld file)
  apply read
  unfold Contracts.Wire.vsockHeld heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem waitFor (it : SocketTransfer) (w : VsockWait) :
    Reports ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' boot_retry_caller

private theorem send (it : SocketTransfer) : Reports (Vsock.send it) := by
  have access (a addr len) : Frames (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  have buffers (bs n fault) : Frames (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
    unfold LinuxUser.Syscalls.Files.readBuffers
    repeat' first | with_reducible exact read Reads.space | with_reducible apply access | boot_retry_caller
  have dropped {α : Type} {op : SysM α} (keeps : Frames op) : Frames (discard op) := by
    show Frames (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | boot_retry_caller
  have peek (m) : Frames (peekAnswers m) := by unfold peekAnswers; repeat' boot_retry_caller
  have gather (bs n) : Frames (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
        | with_reducible apply buffers
        | with_reducible apply read (Reads.succeeds _)
        | with_reducible exact peek _
        | with_reducible apply dropped
        | boot_retry_caller
  have emit (id ev) : Frames (Network.emit id ev) := by rintro _ _ _ h ⟨⟩; exact h
  have setState (id st) : Frames ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro _ _ _ h ⟨⟩; exact tables h
  unfold Vsock.send
  repeat' first
    | with_reducible apply waitFor
    | with_reducible apply Reports.kept (brokenPipe ..)
    | with_reducible apply brokenPipe
    | with_reducible apply socketHeld
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setState
    | boot_retry_caller

theorem resumeSend (it : SocketTransfer) (intr : Bool) : Reports (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | with_reducible apply socketHeld | boot_retry_caller

end ProvableZdr.Gate.Proof.Boot.K2d.SendCaller
