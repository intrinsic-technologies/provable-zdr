import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenObjects
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeBodies
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- Edits made by a non-exiting pipe write. Poll notification rewrites epoll
descriptions, and a full pipe may block the selected task. -/
inductive PipeEdit : KernelData → KernelData → Prop where
  | refl (k) : PipeEdit k k
  | store (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) :
      PipeEdit k {k with pipes := k.pipes.insert id p}
  | epolls (k : KernelData) (f : Epoll.State → Epoll.State) :
      PipeEdit k {k with openFiles := k.openFiles.mapEpolls f}
  | queue {k : KernelData} {tid : Tid} {info : Signal.Info} :
      k.current = some tid → info.number = Signal.SIGPIPE →
      PipeEdit k (k.modifyTask tid fun t => {t with pendingSignals := t.pendingSignals ++ [info]})
  | block {k : KernelData} {tid : Tid} {t : Task} {entry : SyscallEntry} (wait : Wait) :
      k.current = some tid → k.task? tid = some t → t.phase = .syscall entry →
      PipeEdit k (k.setTask tid {t with phase := .blocked entry wait})
  | trans {k m u} : PipeEdit k m → PipeEdit m u → PipeEdit k u

instance : Pre PipeEdit := ⟨.refl, .trans⟩

namespace PipeEdit

private theorem notifyReaders (id) : Walk.Act PipeEdit
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro c _ _ ⟨⟩
  exact .epolls _ _

private theorem notifyWriters (id) : Walk.Act PipeEdit
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro c _ _ ⟨⟩
  exact .epolls _ _

private theorem putPipe (id p) : Walk.Act PipeEdit
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro c _ _ ⟨⟩
  exact .store _ _ _

private theorem blockRun (w) : Walk.Act PipeEdit (Syscalls.block w) := by
  intro ctx last out ran
  obtain ⟨_,tid,t,e,on,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  exact eq ▸ PipeEdit.block w on row phase

private theorem reads {α : Type} {op : SysM α} (h : ProvableZdr.Gate.Proof.Walk.Reads op) :
    Walk.Act PipeEdit op := fun run => h run ▸ PipeEdit.refl _

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (notifyReaders _)
    | with_reducible exact Walk.From.of_act (notifyWriters _)
    | with_reducible exact Walk.From.of_act (putPipe _ _)
    | with_reducible exact Walk.From.of_act (blockRun _)
    | with_reducible exact Walk.From.of_act (reads (reads_readBuffers _ _ _)))

private theorem notify (id first) : Walk.Act PipeEdit
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  apply Walk.Act.of_from
  intro _
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (notify _ _))

private theorem fatal_exits (pid : ProcessId) (status : ExitStatus) :
    (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.Returns)
      (Exit.fatal pid status) (· = .exits) := by
  unfold Exit.fatal
  repeat' first | (rintro _ _ _ ⟨⟩; rfl) | (with_reducible apply
    (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.tail); intro x) | dsimp only | split

private theorem signal {tid : Tid} (t : Task) {c last : Context} {out}
    (on : c.kernel.current = some tid)
    (ran : (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run c = .ok (out,last)) :
    out = .exits ∨ PipeEdit c.kernel last.kernel := by
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := Walk.run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) tid t Signal.SI_USER c mid delivery prep
  cases delivery with
  | dropped => cases tail; exact .inr (eq ▸ .refl _)
  | queued info =>
    have num := prepare_queued_number prep
    obtain ⟨_,_,queued,done_⟩ := Walk.run_bind_ok tail
    cases queued; cases done_
    right
    exact eq ▸ PipeEdit.queue (eq.symm ▸ on) num
  | fatal =>
    obtain ⟨_,ctx,_,called⟩ := Walk.run_bind_ok tail
    exact .inl (fatal_exits _ _ ctx _ _ called)

private def Normal (op : SysM Outcome) : Prop :=
  ∀ {c last : Context} {out}, op.run c = .ok (out,last) → out ≠ .exits → PipeEdit c.kernel last.kernel

private theorem of_act {op : SysM Outcome} (h : Walk.Act PipeEdit op) : Normal op :=
  fun ran _ => h ran

private theorem normal_read {α} {op : SysM α} {f : α → SysM Outcome}
    (read : ProvableZdr.Gate.Proof.Walk.Reads op) (next : ∀ x, Normal (f x)) : Normal (op >>= f) := by
  intro c last out run alive
  obtain ⟨x,mid,one,tail⟩ := Walk.run_bind_ok run
  exact read one ▸ next x tail alive

private theorem normal_pure (v : Outcome) : Normal (pure v) := by
  rintro _ _ _ ⟨⟩ _
  exact .refl _

private theorem branch (b : Prop) [Decidable b] {a z : SysM Outcome} (left : Normal a) (right : Normal z) :
    Normal (if b then a else z) := by split <;> assumption

set_option quotPrecheck false
local notation "Notify" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

private theorem broken (id : PipeId) (first : Bool) (written : Nat) : Normal (do
    let sent ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER
    Notify id first
    if sent matches .exits then return .exits
    return .returns (WriteResult written Errno.EPIPE)) := by
  intro c last out run alive
  obtain ⟨tid,c1,cur,rest1⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,on⟩ := run_getCurrent cur
  obtain ⟨t,c2,task,rest2⟩ := Walk.run_bind_ok rest1
  obtain ⟨rfl,_⟩ := run_getCurrentTask task
  obtain ⟨sent,mid,sig,rest3⟩ := Walk.run_bind_ok rest2
  obtain ⟨_,next,wake,done_⟩ := Walk.run_bind_ok rest3
  rcases signal t on sig with died | ordinary
  · subst sent
    cases done_
    exact (alive rfl).elim
  · have after := ordinary.trans (notify id first wake)
    cases sent <;> cases done_ <;> exact after

set_option maxHeartbeats 3000000 in
theorem writePass (file opened id buffers count written first) :
    Normal ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  rw [Contracts.Reply.pipe_write_pass_def]
  apply normal_read (fun run => congrArg Context.kernel (Good.pipeOf_run run).1)
  intro _
  apply normal_read ProvableZdr.Gate.Proof.Walk.Reads.getState
  intro _
  peel_jp
  apply branch
  · exact broken _ _ _
  · apply of_act
    apply Walk.Act.of_from
    intro _
    repeat' hwalk

theorem scalar (file opened id buffer count) : Normal (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  dsimp +zetaHave only
  apply branch
  · exact normal_pure _
  · exact writePass _ _ _ _ _ _ _

theorem vector (file opened id address count) : Normal (Pipe.vector file opened id address count true) := by
  unfold Pipe.vector
  apply normal_read (ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _)
  intro imported
  cases imported <;> simp only [↓reduceIte] <;> first | exact writePass _ _ _ _ _ _ _ | exact normal_pure _

end PipeEdit
end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
