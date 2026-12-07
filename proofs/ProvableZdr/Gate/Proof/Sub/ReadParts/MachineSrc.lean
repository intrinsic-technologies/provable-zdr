import ProvableZdr.Gate.Proof.ReadMachineHistorySrc
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Contracts.Wire.ReadReply

/-! # The control of a PID-1 read's successor at one source

`readSuccessor_control` (`Machine.lean`) at one source with its `SourceFacts`, outside
`Machine.HistoryInduction`: the saved receive of a resumed read is `readWaitOrigin_src`, and a
blocking completion deselects PID 1 by the engine's own step (`block_current`), not by
`MachineInv` of the successor. -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts.Wire
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Copy of the private `block_observed` (`Contracts/Wire/ReadReply.lean`): a blocked
completion leaves the handler's blocked phase in the successor. -/
private theorem block_observed {s u : KernelState} {r : Result} {t en w es}
    (out : r.outcome = .blocked) (found : r.kernel.task? pid1 = some t)
    (phase : t.phase = .blocked en w) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    (u.external.task? pid1).map Task.phase = some (.blocked en w) ∧ es = r.events := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step
    exact ⟨congrArg (Option.map Task.phase) found |>.trans (congrArg some phase),rfl⟩
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    refine ⟨?_,rfl⟩
    change ((Rseq.scheduleRefreshFor r.kernel pid1).task? pid1).map Task.phase = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,found,Rseq.scheduleRefresh,phase]

/-- A blocking completion leaves no current task. -/
theorem block_current {s u : KernelState} {r : Result} {t es} (out : r.outcome = .blocked)
    (step : Engine.completeSyscall P s t r = .next u es) : u.external.current = none := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step
    rfl
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    rfl

/-- The control of the successor of PID 1's initial read reply. -/
theorem reply_control_on {h s w answers u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadControl u := by
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr
  subst pid
  subst nr
  obtain ⟨r, dispatch, finish, _, _, effect, _⟩ := read_site_dispatch_checked inv site step call rfl rfl
  obtain ⟨ref, pend, nrRef, argsEq, _⟩ := Contracts.Attempt.call_reply rfl call
  obtain ⟨found, phase, current⟩ := Contracts.Attempt.ref_task ref
  have zeroNat : (Engine.syscallNumber ref.entry.context).toNat = 0 := nrRef.symm
  have retPC := read_return_pc (mi.pid1Ctx.pending found phase) zeroNat
  cases how : r.outcome with
  | returns v =>
    rw [how] at effect
    obtain ⟨tasksR⟩ := effect
    have quietR : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false := by
      intro t ht
      have old : s.external.task? pid1 = some t := by simpa only [KernelData.task?, tasksR] using ht
      obtain ⟨_, facts⟩ := mi.procs
      exact ⟨inv.endpoint.pid1Quiet.not_pending old, mi.childCalls.refresh facts.tasks old⟩
    have zero : Engine.syscallNumber ref.entry.context = 0 := BitVec.eq_of_toNat_eq zeroNat
    have ran : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
        (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
      rw [zero, ← argsEq]
      exact dispatch
    have saved : ∀ c' : KernelData.PendingSyscall r.kernel pid1, c'.entry.returnPoint.rip = 0x4000d0 := by
      intro c'
      obtain ⟨found', phase', _⟩ := Contracts.Attempt.ref_task c'
      have old : s.external.task? pid1 = some c'.task := by simpa only [KernelData.task?, tasksR] using found'
      have sameT : c'.task = ref.task := Option.some.inj (old.symm.trans found)
      have sameE : c'.entry = ref.entry :=
        Task.Phase.syscall.inj (phase'.symm.trans ((congrArg Task.phase sameT).trans phase))
      rw [sameE]
      exact retPC
    have handler : ReturningHandler s 0x4000d0 v r.events (.reply answers) :=
      .reply pend (inv.endpoint.pid1Process.seccomp ref) ran how quietR saved rfl
    exact .returned (returning_handler_cut handler step).1
  | blocked =>
    rw [how] at effect
    cases effect with
    | @blocked tid t en wait selected found0 phase0 _ tasksEq =>
      have sameTid : tid = pid1 := Option.some.inj (selected.symm.trans current)
      subst sameTid
      have sameT : t = ref.task := Option.some.inj (found0.symm.trans found)
      subst sameT
      have sameE : en = ref.entry := Task.Phase.syscall.inj (phase0.symm.trans phase)
      subst sameE
      have present : r.kernel.task? pid1 = some {ref.task with phase := .blocked ref.entry wait} := by
        simp only [KernelData.task?, tasksEq, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self]
      obtain ⟨observed, _⟩ := block_observed how present rfl finish
      obtain ⟨t', lookup, blockedU⟩ : ∃ t', u.external.task? pid1 = some t' ∧ t'.phase = .blocked ref.entry wait := by
        cases hu : u.external.task? pid1 with
        | none => rw [hu] at observed; cases observed
        | some t' =>
          rw [hu] at observed
          exact ⟨t', rfl, Option.some.inj observed⟩
      have none_ := block_current how finish
      exact .blocked (by rw [none_]; simp) lookup blockedU zeroNat
  | _ => rw [how] at effect; cases effect

/-- The control of the successor of a resume of PID 1's blocked read, from the saved receive at
its source. -/
theorem resume_control_on {h s w answers u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (origin : ReadWaitOriginAt h s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadControl u := by
  obtain ⟨_, task, entry, wait, found, phase, number, arguments, _⟩ := Contracts.Attempt.call_resume rfl call
  have zeroNat : (Engine.syscallNumber entry.context).toNat = 0 := number.symm.trans nr
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq zeroNat
  have retPC := read_return_pc (mi.pid1Ctx.blocked found phase) zeroNat
  obtain ⟨file, flags, shape, range, held⟩ := origin site found phase zero
  let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
  let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
  have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
  obtain ⟨_, post⟩ := read_resume_successor_on inv mi site step call pid nr found blocked
    (args := args) rfl range held
  obtain ⟨r, ran, uExt⟩ := Contracts.Attempt.resume_step_run step
  have kept := Pid1Phase.resume_saved inv mi ran
  have away : u.external.current ≠ some pid1 := by
    intro cur
    exact read_blocked_not_current mi found phase (kept.selected (uExt ▸ cur))
  obtain ⟨t, lookup, again | ⟨v, parked, _⟩⟩ := post
  · exact .blocked away lookup again zeroNat
  · refine .returned (value := (entry.complete v).get .rax) (.parked away lookup parked ?_ rfl)
    change (entry.complete v).RIP = 0x4000d0
    simp only [SyscallEntry.complete]
    exact retPC

/-- `readSuccessor_control` at one source with its `SourceFacts`. -/
theorem readSuccessor_control_src {h s w d u es c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadControl u := by
  cases d with
  | reply answers => exact reply_control_on inv src.machine site step call pid nr
  | resume tid answers =>
    obtain ⟨owner, _⟩ := Contracts.Attempt.call_resume rfl call
    cases owner.symm.trans pid
    exact resume_control_on inv src.machine (readWaitOrigin_src inv src) site step call pid nr
  | _ => cases call

end ProvableZdr.Gate.Proof.ReadParts
