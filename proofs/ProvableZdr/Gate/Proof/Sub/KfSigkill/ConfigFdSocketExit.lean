import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeer
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecOffsets
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExit
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs Walk KernelFrame Released

/-- Releasing a departing task can delete its last socket reference. Every socket still
present after the release has exactly its original row. -/
theorem departure {k u : KernelData} {task events} (only : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u,events)) : Files.SocketSurvivors k u := by
  let A (v : KernelData) := Files.SocketSurvivors k v
  have post : ReleaseAfter A := by
    refine ⟨?_, ?_, ?_⟩
    · rintro g fd old ⟨v, es⟩ run
      exact old.trans (Files.release_open_survivors (old.protocols only) run)
    · rintro g fd old ⟨v, es⟩ run
      exact old.trans (Files.release_one_survivors (old.protocols only) run)
    · intro g old time v eq
      rcases eq with rfl | rfl <;> exact old
  -- lean-x86: no unix sockets, so the departing table's write-space rule is gone.
  have pre : ReleaseBefore task A := ⟨fun old _ => old, post.checked⟩
  exact release_table_fold pre post (show A k from .refl _) (fun old _ _ _ _ _ _ _ => old) ran

private theorem retired {k : KernelData} {tid pid} :
    (VM.retireExitTask k tid pid).sockets = k.sockets := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | rfl | split | dsimp only [Id.run]

private theorem stage (base : KernelData) : Extra.ExitGroupFrame.PreservesStage (Files.SocketSurvivors base) := by
  intro child c l tid task work clear out active old off current found _ ran
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_, _, _, mem, eq⟩ := exit_cleanup_body active.handler.facts current found st ran
    rw [eq]
    cases mem
    exact old
  | release =>
    obtain ⟨k, answers, events, growths, cpu⟩ := c
    rw [VM.exit_release_run k tid task work clear answers events growths cpu current found st] at ran
    let marked := VM.finishExitStage k tid work .notify
    cases released : marked.releaseDeparted [task] with
    | error err =>
      rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran
      contradiction
    | ok u =>
      -- lean-x86: `releaseDeparted` returns the kernel alone, installed by `setReleased`.
      rw [show (VM.finishExitStage k tid work .notify).releaseDeparted [task] = _ from released] at ran
      have kept := old.trans (departure (k := marked) (u := u) active.sockets
        (KernelData.releaseDepartedE_of_ok released))
      first
        | (cases ran; exact kept)
        | (simp only [setReleased_run] at ran; cases ran; exact kept)
  | notify =>
    obtain ⟨_, _, _, _, report, finish⟩ := exit_notify_exact active.handler.facts off current found st ran
    have choices := report.finish_choices active.handler.facts active.init active.quiet active.handler.ready.actions off finish
    intro id sock got
    apply old id sock
    have same : l.kernel.sockets = c.kernel.sockets := by
      rcases choices with eq | eq <;> rw [eq] <;> exact retired
    change l.kernel.sockets.socket? id = some sock at got
    exact same ▸ got

private theorem commit (base : KernelData) : Extra.ExitGroupFrame.PreservesCommit (Files.SocketSurvivors base) := by
  intro child k tid task active old off found proc status id sock got
  have frame := congrArg KernelData.sockets
    (KernelFrame.Stored.groupExit k task.process proc status (k.threadsInOrder task.process)).fields
  have same : (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)).sockets = k.sockets := frame
  exact old id sock (by simpa only [KernelData.socket?, same] using got)

/-- Both the staged and synchronous exit_group paths preserve every surviving socket,
including when a stack growth precedes dispatch. -/
theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Files.SocketSurvivors s.external r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  rw [number] at ran
  let raw := Engine.syscallArguments call.entry.context
  let op := ExitGroup.execute (raw.arg1.setWidth 32)
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, accepted, kernel⟩ := runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out, mid, body, tail⟩ := run_bind_ok accepted
  obtain ⟨rfl, kept⟩ := retry_exit (body := op) (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (P := fun k => ExitGroupCall.Active child k ∧ (k.current = some tid ∧ k.task? tid = some call.task) ∧
      Files.SocketSurvivors s.external k)
    (Q := fun out k => out = .exits ∧ Files.SocketSurvivors s.external k)
    (fun k id addr n perm kind h => ⟨h.1.grow id addr n perm kind, (by
      unfold StackGrowth.grow; split <;> exact h.2.1), by unfold StackGrowth.grow; split <;> exact h.2.2⟩)
    (fun h one => Extra.ExitGroupFrame.group (stage _) (commit _) h.1 h.2.2 h.2.1.1 h.2.1.2 off one)
    ⟨.of_machine mi facts, ⟨current, found⟩, .refl _⟩ body
  obtain ⟨_, midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  rwa [kernel, ← midEq]

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketExit
