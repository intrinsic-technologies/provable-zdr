import ProvableZdr.Gate.Proof.Machine.Extra.ConnectResume
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReply
import ProvableZdr.Gate.Proof.Machine.Extra.PauseStep
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem connect_end_stop {h s t entry file opened id released es}
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (unique : VsockConnectHolderUnique s.external)
    (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (atFile : s.external.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (result : ConnectRetryEnd s.external pid1 t entry file id released) :
    let u := {s with external := released}
    KernelStop (h ++ [⟨s,.resume pid1 [],u,es⟩]) u := by
  cases result with
  | blocked =>
    exact recorded_step stop noStart found blocked s.external.time _ (.inl blocked.symm)
  | @returned tab a b state value restart released events edit vsock rows drop =>
    let k := connectParked s.external pid1 t entry value restart
    let changed := {k with sockets := tab}
    let u := {s with external := released}
    have frame : RecordedRetry s.external k pid1 t entry :=
      ⟨_,restart,.inr (.inr ⟨value,rfl⟩),by simp [k,connectParked,task?_setTask],
        fun i ne => by simp [k,connectParked,task?_setTask,ne.symm],rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ row => row⟩
    have base := recorded_retry_at (d := .resume pid1 []) (es := es) (after := u) stop noStart found blocked frame rows
    have gone : ∀ i other, k.task? i = some other → other.heldWait ≠ some (.socket (.vsock (.connect file))) := by
      intro i other hit
      by_cases same : i = pid1
      · subst i
        simp [k,connectParked,task?_setTask] at hit
        cases hit
        intro eq
        cases eq
      · exact unique.other found blocked same (by simpa [k,connectParked,task?_setTask,Ne.symm same] using hit)
    have seed : KernelStop (h ++ [⟨s,.resume pid1 [],u,es⟩]) {s with external := changed} :=
      ConnectSocketChange.stop (s := {s with external := k}) base mi.sockets edit atFile target gone
    have only : OnlyVsockSockets changed := by
      intro i sk hit
      by_cases same : i = id
      · subst i
        cases Option.some.inj (edit.after.symm.trans hit)
        exact ⟨_,vsock⟩
      · exact mi.sockets i sk ((edit.other i same).symm.trans hit)
    have tables : ReleaseTables changed := ⟨seed.files,seed.ownership.1,seed.ownership.2,only,
        mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    change changed.releaseOpenFilesChecked ((Wait.socket (.vsock (.connect file))).releaseOrder changed.openFileHeld) =
      .ok (released,events) at drop
    cases held : changed.openFileHeld file with
    | true =>
      simp [Wait.releaseOrder,Wait.references,SocketWait.references,held,KernelData.releaseOpenFilesChecked,
        pure,Except.pure] at drop
      obtain ⟨eq,_⟩ := drop
      exact Eq.mp (congrArg (fun k => KernelStop (h ++ [⟨s,.resume pid1 [],u,es⟩]) {s with external := k}) eq) seed
    | false =>
      obtain ⟨actual,output,release,_⟩ := release_open_frame tables file
      -- lean-x86: `release_open_frame` concludes the `E` form; the fold of
      -- `releaseOpenFilesChecked` runs the plain `releaseOpenFileChecked`.
      have inner : changed.releaseOpenFileChecked file = .ok actual := by
        unfold KernelData.releaseOpenFileCheckedE at release
        split at release
        next _ hit => cases release; exact hit
        next => cases release
      simp [Wait.releaseOrder,Wait.references,SocketWait.references,held,KernelData.releaseOpenFilesChecked,
        List.foldlM,inner,pure,Except.pure,bind,Except.bind] at drop
      obtain ⟨eq,_⟩ := drop
      cases eq
      exact release_checked_stop (s := {s with external := changed}) seed tables release

/-- The native retry either reinstalls the blocked row or releases the saved
socket reference after parking the parent. Both outcomes retain the host CPU. -/
theorem connect_retry_result {h s u t entry file answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es) :
    answers = [] ∧ ∃ opened id released,
      s.external.openFiles.openFiles.get? file = some opened ∧ opened.target = .socket id ∧
      u = {s with external := released} ∧ ConnectRetryEnd s.external pid1 t entry file id released := by
  obtain rfl := connect_answers_empty stop mi found blocked accepted
  obtain ⟨_,facts⟩ := mi.procs
  have off := Procs.blocked_off_current facts.tasks found blocked
  obtain ⟨opened,id,sock,state,atFile,target,socket,vsock,allowed⟩ := connectSource stop found blocked (.inl rfl)
  have protocol : sock.protocolState = .vsock state := by
    unfold LinuxUser.Socket.vsockState? at vsock
    split at vsock <;> cases vsock <;> assumption
  let c : Context := ⟨s.external,[],[],none,Engine.cpuInfo P⟩
  let before := {c with failedGrowths := some []}
  obtain ⟨last,body,clean,unused,result⟩ := connect_step_result (c := before) found blocked off (by intro h; cases h)
    (mi.pid1.pid1Quiet.not_pending found) mi.pid1.noKvm (transfer_unwatched stop.files file)
    atFile target socket protocol (by cases state <;> exact allowed)
  have wrapped := resume_sweep_ok (c := before) found body clean
  have grow := VM.growingStacks_run_ok (withDriverReleaseOnCompletion pid1 (resumeStep pid1)) c last 0 wrapped
  obtain ⟨r,raw,rfl⟩ := Resume.resume_cases accepted
  change Syscalls.run _ _ (growingStacks (withDriverReleaseOnCompletion pid1 (resumeStep pid1))) _ = _ at raw
  simp only [Syscalls.run,runOutcome,StateT.run_map] at raw
  unfold c at grow
  rw [grow] at raw
  change last.answers = [] at unused
  simp only [bind,Except.bind,Functor.map,Except.map,unused] at raw
  cases raw
  exact ⟨rfl,opened,id,_,atFile,target,rfl,result⟩

/-- A quiet PID-1 connect retry may consume a pending reset, return a stored
failure, complete a live connection, or reblock on the original endpoint. -/
theorem connect_retry_step {h s u t entry file answers es} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (unique : VsockConnectHolderUnique s.external)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.connect file))))
    (accepted : Engine.step P s (.resume pid1 answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  obtain ⟨rfl,opened,id,released,atFile,target,rfl,result⟩ :=
    connect_retry_result stop mi found blocked accepted
  exact connect_end_stop stop mi noStart unique found blocked atFile target result

end ProvableZdr.Gate.Proof.Extra.KernelStop
