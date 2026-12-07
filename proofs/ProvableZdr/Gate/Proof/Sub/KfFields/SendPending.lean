import ProvableZdr.Gate.Proof.Machine.Extra.SendRetryTrace
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace
import ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SendPending
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket Walk
open Extra.KernelStop

private abbrev Calling := Pid1Retry.Calling
private abbrev Frames (files : OpenFileTable → Prop) {α} (op : SysM α) := Files.WriteActions.KernelKeeps (Calling files) op
private abbrev readFrame := @Pid1Retry.read
private abbrev tables := @Pid1Retry.tables
private abbrev Gives := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
  ProvableZdr.Gate.Proof.Extra.KernelStop.Gives)
private abbrev returns (out : Outcome) := ∃ v, out = .returns v

private inductive Ended (k : KernelData) : Outcome → Prop
  | returned (v) : k.current = some pid1 → Ended k (.returns v)
  | blocked : ∀ t e w, k.task? pid1 = some t → t.phase = .blocked e w → Ended k .blocked

private def Ends (files : OpenFileTable → Prop) (op : SysM Outcome) := ∀ {c last out},
  Calling files c.kernel → op.run c = .ok (out,last) → Ended last.kernel out

private theorem ret {files o} (v : returns o) : Ends files (pure o) := by
  rintro c l out ⟨_,_,sel,_⟩ ran
  cases ran
  obtain ⟨v,rfl⟩ := v
  exact .returned _ sel

private theorem stop {files} (why) : Ends files (throw why) := by intro _ _ _ _ h; cases h

private theorem seq {files α} {op : SysM α} {f : α → SysM Outcome} (first : Frames files op)
    (next : ∀ v, Ends files (f v)) : Ends files (op >>= f) := by
  intro c l o h ran
  obtain ⟨v,mid,a,b⟩ := run_bind_ok ran
  exact next v (first h a) b

private theorem block {files} (w) : Ends files (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨rfl,id,t,e,sel,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rcases h with ⟨_,_,cur,_⟩
  cases Option.some.inj (cur.symm.trans sel)
  rw [eq]
  exact .blocked {t with phase := .blocked e w} e w (by simp [task?_setTask]) rfl

private theorem signal_returns {files : OpenFileTable → Prop} {target receiver c l out}
    (h : Calling files c.kernel) (ran : (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER).run c = .ok (out,l)) :
    returns out := by
  unfold Tkill.send at ran
  obtain ⟨how,mid,prep,rest⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid how prep
  cases how with
  | dropped _ => cases rest; exact ⟨_,rfl⟩
  | queued info => obtain ⟨_,_,_,done_⟩ := run_bind_ok rest; cases done_; exact ⟨_,rfl⟩
  | fatal =>
    obtain ⟨caller,next,get,fatal⟩ := run_bind_ok rest
    obtain ⟨rfl,cur⟩ := run_getCurrentTask get
    obtain ⟨_,root,sel,t,e,hit,group,_⟩ := h
    rw [eq] at cur
    have same : t = caller := by simpa only [KernelData.currentTask?,sel,Option.bind_some,hit,Option.some.injEq] using cur
    subst caller
    change (Exit.fatal t.process _).run next = _ at fatal
    rw [group] at fatal
    unfold Exit.fatal at fatal
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,eq,root] at fatal
    contradiction

private theorem broken {files} (n flags) : Ends files (Stream.brokenPipe n flags) := by
  intro c l o h ran
  have kept := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendRetryTrace
    ProvableZdr.Gate.Proof.Extra.KernelStop.SendRetry.brokenPipe) n flags h ran
  obtain ⟨_,_,sel,_⟩ := kept
  suffices normal : returns o by obtain ⟨v,rfl⟩ := normal; exact .returned _ sel
  unfold Stream.brokenPipe at ran
  split at ran
  · obtain ⟨id,c1,a,tail⟩ := run_bind_ok ran
    obtain ⟨task,c2,b,tail⟩ := run_bind_ok tail
    obtain ⟨out,c3,sig,tail⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrent a
    obtain ⟨rfl,_⟩ := run_getCurrentTask b
    obtain ⟨v,rfl⟩ := signal_returns h sig
    cases tail; exact ⟨_,rfl⟩
  · cases ran; exact ⟨_,rfl⟩

private theorem branches {files} (p : Prop) [Decidable p] (a b : SysM Outcome)
    (yes : p → Ends files a) (no : ¬ p → Ends files b) : Ends files (if p then a else b) := by split <;> solve_by_elim

local macro "send_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ret ⟨_,rfl⟩
  | with_reducible apply stop
  | with_reducible apply block
  | with_reducible refine branches _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine seq ?_ (fun _ => ?_)
  | with_reducible exact readFrame Reads.getState
  | with_reducible exact readFrame Reads.task
  | with_reducible exact readFrame Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine Pid1Retry.list _ _ _ (fun _ _ => ?_)
  | split)

private theorem waiting {files} (it : SocketTransfer) (w) :
    Ends files ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' send_step

private abbrev Packet := Option Outcome × SocketTransfer × Nat
private def Normal (a : Packet) := ∀ o, a.1 = some o → returns o
private abbrev Finished := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
  ProvableZdr.Gate.Proof.Extra.KernelStop.Finished) Normal

private theorem range {files} (r : Std.Legacy.Range) (z : Packet) (f : Nat → Packet → SysM (ForInStep Packet))
    (next : Packet → SysM Outcome) (start : Normal z) (frame : ∀ i p, Frames files (f i p))
    (each : ∀ i p, Normal p → Gives Finished (f i p)) (tail : ∀ p, Normal p → Ends files (next p)) :
    Ends files (forIn r z f >>= next) := by
  intro c last o h ran
  obtain ⟨v,mid,loop,rest⟩ := run_bind_ok ran
  have kept := Pid1Retry.range r z f frame h loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have valid := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
    ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.loop) _ z f start each loop
  exact tail v valid kept rest

private theorem packet_stopped (completed : Nat) (er : Errno) (it : SocketTransfer) (n : Nat) :
    Gives Finished (pure (.done (some (Stream.stopped completed er),it,n))) := by
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret)
  intro o eq
  obtain rfl := Option.some.inj eq
  exact ⟨_,rfl⟩

private theorem packet_yield (it : SocketTransfer) (n : Nat) :
    Gives Finished (pure (.yield (none,it,n))) := by
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret)
  intro _ eq
  cases eq

local macro "finish_packet" : tactic => `(tactic| repeat' (try dsimp only) <;> first
  | with_reducible apply packet_stopped
  | with_reducible apply packet_yield
  | with_reducible refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.bind) (fun x => ?_)
  | split)

private theorem send {files} (it : SocketTransfer) : Ends files (Vsock.send it) := by
  have access (a addr len) : Frames files (checkUserAccess a addr len) :=
    readFrame fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  have buffers (bs n fault) : Frames files (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
    unfold LinuxUser.Syscalls.Files.readBuffers
    repeat' first | with_reducible exact readFrame Reads.space | with_reducible apply access | send_step
  have dropped {α : Type} {op : SysM α} (keeps : Frames files op) : Frames files (discard op) := by
    show Frames files (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | send_step
  have peek (m) : Frames files (peekAnswers m) := by unfold peekAnswers; repeat' send_step
  have gather (bs n) : Frames files (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply buffers
      | with_reducible exact readFrame (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | send_step
  have emit (id ev) : Frames files (Network.emit id ev) := by rintro _ _ _ h ⟨⟩; exact h
  have setState (id st) : Frames files ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro _ _ _ h ⟨⟩; exact tables h
  have base (n : Nat) : Normal (none,it,n) := by intro o h; cases h
  have brokenTail (n flags) : Ends files (Stream.brokenPipe n flags >>= fun out => pure out) := by
    intro c l o h ran
    obtain ⟨a,mid,b,tail⟩ := run_bind_ok ran
    cases tail; exact broken n flags h b
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply waiting
    | with_reducible apply brokenTail
    | with_reducible apply broken
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.SendRetry.socketHeld)
    | with_reducible refine range _ _ _ _ (base _) (fun i p => ?_) (fun i p good => by finish_packet) (fun p good => ?_)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setState
    | with_reducible exact readFrame (Reads.errors _)
    | (apply ret; exact good _ (by assumption))
    | send_step

private theorem resume {files} (it : SocketTransfer) (intr : Bool) : Ends files (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | send_step

/-- An actual send retry by global PID 1 records a return or another block.
Neither path, including an attempted SIGPIPE termination, leaves a pending syscall. -/
private theorem trace_no_pending {g m : KernelData} {task entry old new e}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : task.process = .namespaceInit)
    (checks : ∀ body, Resume.ChosenBody pid1 task entry old body → Ends (fun _ => True) body)
    (trace : Resume.RetryTrace g m pid1 task entry old)
    (found : m.task? pid1 = some new) : new.phase ≠ .syscall e := by
  obtain @⟨body,c,mid,out,committed,es,choice,start,ran,recorded,release⟩ := trace
  have caller : Calling (fun _ => True) c.kernel := by
    rw [start]
    refine Pid1Retry.Calling.mk trivial global rfl ⟨{task with phase := .syscall entry},entry,?_,init,rfl⟩
    simp [Resume.started,task?_setTask]
  have finish := checks body choice caller ran
  rw [KernelData.task?,tasks_after_release release] at found
  cases finish with
  | returned v sel =>
    cases recorded with
    | returns caller t val current hit =>
      cases Option.some.inj (sel.symm.trans current)
      change ((_: KernelData).setTask pid1 _).task? pid1 = some new at found
      rw [task?_setTask,ite_eq_left rfl] at found
      cases found
      dsimp only [Resume.returnedTask]
      split <;> exact nofun
  | blocked t saved w row ph =>
    cases recorded
    change (_ : KernelData).task? pid1 = some new at found
    cases Option.some.inj (row.symm.trans found)
    rw [ph]
    exact nofun

theorem no_pending {g m : KernelData} {task entry it new e}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : task.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 task entry (.socket (.vsock (.send it))))
    (found : m.task? pid1 = some new) : new.phase ≠ .syscall e := by
  apply trace_no_pending global init _ trace found
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply resume

private theorem after_signal {files target receiver} {f : Outcome → SysM Outcome}
    (next : ∀ v, Ends files (f (.returns v))) :
    Ends files (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER >>= f) := by
  intro c l o h ran
  obtain ⟨v,mid,sent,rest⟩ := run_bind_ok ran
  obtain ⟨n,rfl⟩ := signal_returns h sent
  exact next n (Pid1Retry.signal _ _ h sent) rest

private abbrev AllFiles : OpenFileTable → Prop := fun _ => True
private abbrev pipeGet := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.getPipe)
private abbrev pipeOf := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.pipeOf)
private theorem afterWrite (id : PipeId) (first : Bool) : Frames AllFiles
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.notifyAfterWrite)
    (files := AllFiles) (fun _ _ _ => trivial) id first

private theorem notifyReaders (id : PipeId) : Frames AllFiles
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.notifyReaders)
    (files := AllFiles) (fun _ _ _ => trivial) id

set_option maxHeartbeats 1600000 in
private theorem pipe_pass (file : OpenFileId) (opened : OpenFile) id buffers count written first :
    Ends AllFiles ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Frames AllFiles (discard readAnswer) := by
    rintro ⟨k,answers,events,failed,cpu⟩ _ _ st ran
    cases answers <;> cases ran; exact st
  have dropped {α : Type} {op : SysM α} (keeps : Frames AllFiles op) : Frames AllFiles (discard op) := by
    show Frames AllFiles (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | send_step
  have peek (m) : Frames AllFiles (peekAnswers m) := by unfold peekAnswers; repeat' send_step
  -- The write pass (lean-x86) reads its failure choice first.
  have writeChoice (chunks) : Frames AllFiles (Pipe.WriteChoice.read chunks) := by
    unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact discardAnswer | with_reducible apply dropped | send_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply writeChoice
    | with_reducible apply pipeOf
    | contradiction
    | with_reducible refine after_signal (fun v => ?_)
    | with_reducible exact readFrame (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.currentRead)
    | with_reducible apply afterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.readBuffers)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.setPipe)
    | send_step

private theorem pipe_resume (file buffers count written) : Ends AllFiles (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply pipeGet | with_reducible apply pipe_pass | send_step

private theorem pipe_interrupt (file written) : Ends AllFiles (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first | with_reducible apply pipeGet | with_reducible apply pipeOf
                | with_reducible apply afterWrite | send_step

/-- A scalar or vector pipe writer in global PID 1 returns or blocks after the
SIGPIPE check. Its retry cannot install another pending call. -/
theorem pipe_no_pending {g m : KernelData} {task entry old file new e}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : task.process = .namespaceInit)
    (kind : PipeWriteOn file old) (trace : Resume.RetryTrace g m pid1 task entry old)
    (found : m.task? pid1 = some new) : new.phase ≠ .syscall e := by
  apply trace_no_pending global init _ trace found
  intro body chosen
  cases kind <;> cases chosen <;> rename_i eq <;> cases eq <;> first | apply pipe_resume | apply pipe_interrupt

private abbrev Reports := privconst% ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal
  ProvableZdr.Gate.Proof.Extra.KernelStop.RetryNormal.Reports

private theorem of_report {shape : Wait → Prop} {op : SysM Outcome} (report : Reports shape op) : Ends AllFiles op := by
  intro c l o h ran
  obtain ⟨current,⟨v,rfl⟩ | ⟨rfl,tid,t,e,w,sel,row,phase,_⟩⟩ := report ran
  · exact .returned _ (current.trans h.selected)
  · have id := Option.some.inj ((current.trans h.selected).symm.trans sel)
    subst tid
    exact .blocked _ _ _ row phase

theorem connect_no_pending {g m : KernelData} {task entry file new e}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : task.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 task entry (.socket (.vsock (.connect file))))
    (found : m.task? pid1 = some new) : new.phase ≠ .syscall e := by
  apply trace_no_pending global init _ trace found
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply of_report <;>
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal ProvableZdr.Gate.Proof.Extra.KernelStop.RetryNormal.connect)

theorem child_no_pending {g m : KernelData} {task entry target addr usage new e}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : task.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 task entry (.child target addr usage))
    (found : m.task? pid1 = some new) : new.phase ≠ .syscall e := by
  apply trace_no_pending global init _ trace found
  intro body chosen
  cases chosen <;> rename_i eq <;> cases eq <;> first
    | exact ret ⟨_,rfl⟩
    | apply of_report; apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RetryNormal ProvableZdr.Gate.Proof.Extra.KernelStop.RetryNormal.child)

end ProvableZdr.Gate.Proof.Sub.KfFields.SendPending
