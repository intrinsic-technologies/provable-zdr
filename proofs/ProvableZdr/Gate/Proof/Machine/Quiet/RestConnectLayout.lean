import ProvableZdr.Gate.Proof.Machine.Quiet.RestHandlerLayout
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectFrames
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectRetryStep
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

private theorem connect_wait {entry reason}
    (saved : ParentWaitArgs entry reason) (nr : Engine.syscallNumber entry.context = 42) :
    ∃ fd, reason = .socket (.vsock (.connect fd)) := by
  cases reason <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at saved | contradiction | simp_all

private theorem connect_end_storage {k t en file id u}
    (sockets : OnlyVsockSockets k) (free : VM.NoKvm k)
    (result : ConnectRetryEnd k pid1 t en file id u) : ImageStorage k u := by
  cases result with
  | blocked => exact .same rfl rfl
  | @returned tab a b state value restart released events edit vsock rows drop =>
    let changed := {connectParked k pid1 t en value restart with sockets := tab}
    have only : OnlyVsockSockets changed := by
      intro i sock found
      by_cases eq : i = id
      · subst i
        cases Option.some.inj (edit.after.symm.trans found)
        exact ⟨_,vsock⟩
      · exact sockets i sock ((edit.other i eq).symm.trans found)
    have clean : VM.NoKvm changed := ⟨free.files,free.vms⟩
    change changed.releaseOpenFilesChecked ((Wait.socket (.vsock (.connect file))).releaseOrder changed.openFileHeld)
      = .ok (_,events) at drop
    cases held : changed.openFileHeld file with
    | true =>
      simp [Wait.releaseOrder,Wait.references,SocketWait.references,held,KernelData.releaseOpenFilesChecked,
        pure,Except.pure] at drop
      obtain ⟨rfl,_⟩ := drop
      exact .same rfl rfl
    | false =>
      cases h : changed.releaseOpenFileChecked file with
      | error err =>
        simp [Wait.releaseOrder,Wait.references,SocketWait.references,held,KernelData.releaseOpenFilesChecked,
          h,bind,Except.bind] at drop
      | ok result =>
        -- The checked release returns the kernel alone (`LinuxLemmas/Close`)
        simp [Wait.releaseOrder,Wait.references,SocketWait.references,held,KernelData.releaseOpenFilesChecked,
          List.foldlM,h,pure,Except.pure,bind,Except.bind] at drop
        obtain ⟨rfl,_⟩ := drop
        obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok h
        have frame := KernelFrame.release_file_pure changed file clean only
        exact .same frame.spaces frame.backing

/-- Connecting a VSOCK may grow the parsing stack or block. A resumed
connection may release its last descriptor. Neither path rewrites the loaded image. -/
theorem connect_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 42) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    rw [nr] at ran
    obtain ⟨last,raw,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := fun x => growingStacks (Socket.Connect.execute (.decode x))) rfl ran
    have storage := ImageStorage.growing (op := Socket.Connect.execute (.decode c.args))
      (fun {_ _ _ _ _} pk failure => ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
        ProvableZdr.Gate.Proof.PrefixSyscalls.connectBody_cur) (fun _ => False) _ _ _).grew pk rfl
          (.refl ..) (.refl _) (.refl _) failure)
      (fun {ctx next value} pk ok => by
        have shape := (ConnectOps.execute_final pk.sockets _ (rfl : ctx.kernel = ctx.kernel) ok).1
        have spaces := congrArg KernelData.spaces shape
        have store := congrArg KernelData.backing shape
        have files := congrArg KernelData.openFiles shape
        have devices := congrArg (fun k : KernelData => k.drivers.kvm) shape
        exact ⟨.same spaces store, ConnectOps.noKvm_of pk.noKvm files devices⟩)
      (src.extra.prefixData src.machine) raw
    exact (release storage.2) ▸ storage.1
  · change d = .resume c.tid a at dec
    rw [pid] at dec
    subst d
    obtain ⟨_,t,en,reason,found,blocked,num,_⟩ := Contracts.Attempt.call_resume rfl seen
    obtain ⟨file,rfl⟩ := connect_wait (src.extra.stop.pid1WaitArgs found blocked)
      (BitVec.eq_of_toNat_eq (num.symm.trans nr))
    obtain ⟨_,_,_,released,_,_,shape,result⟩ := connect_retry_result src.extra.stop src.machine found blocked step
    have frame : ImageStorage s.external u.external := by
      rw [shape]
      exact connect_end_storage src.machine.sockets inv.endpoint.noKvm result
    exact frame.layout inv (InvariantExtra.prefixRest_step inv src target step).1.bssValid

end ProvableZdr.Gate.Proof.QuietRest
