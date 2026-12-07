import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSessionPeerReduction
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReply

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill.ConfigFd

theorem target_of_live {ch : SessionFd} {f : OpenFile} (sid : installed.vsock.socketId f = some ch.socket) :
    f.target = .socket ch.socket := by
  change (match f.target with | .socket i => some i | _ => none) = some ch.socket at sid
  cases tag : f.target <;> simp_all

/-- The child's table operation leaves the parent's slot in place. A backed slot yields a
post-call description. The backwards file frame identifies its target with the old socket. -/
theorem file_after_child_call {h s w tid answers r ch} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (files : FilesKept s.external r.kernel) (live : ch.live installed s) :
    SessionFile {s with external := r.kernel} ch := by
  obtain ⟨desc,old,file,tag,_⟩ := live
  have target := target_of_live tag
  simp only [descriptorId, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at desc
  obtain ⟨t,was,tab,tabled,entry,slot,id⟩ := desc
  obtain ⟨_,_,_,tableFrame⟩ := GenModel.CallerTable.child_handler_callerTable src.machine call child ran was
  obtain ⟨tab',tabled',entries,_⟩ := tableFrame tabled
  have backed := (KernelFrame.all_entries_backed inv src).handler inv src.machine call ran
  obtain ⟨f,now⟩ := Option.isSome_iff_exists.mp (backed _ _ tabled' _ entry (entries ▸ slot))
  rw [id] at now
  obtain ⟨f0,previous,_,kept⟩ := files.opened _ _ now
  cases Option.some.inj (file.symm.trans previous)
  exact ⟨f,now,(kept.eq (by simp [target,PlainTarget])).trans target⟩

private theorem dup_files {k nr raw a cpu r} (net : OnlyVsockSockets k)
    (number : nr = 33) (ran : Syscalls.execute k nr raw a cpu = .ok r) : FilesKept k r.kernel := by
  subst nr
  obtain ⟨_,last,space,post,act,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl ran
  rw [eq]
  apply FilesKept.trans _ (Resume.Quiets.driver space sweep).files
  rcases Installs.dup2_run _ act with same | ⟨_,caller,d,_,_,_,placed | ⟨_,_,release⟩⟩
  · rw [same]; exact .refl _
  · rw [placed]; exact .refl _
  · exact (Quiet.releaseChecked (k := k.modifyFileTable caller.fileTable _) net release).files

theorem present_of_file {s : KernelState} {ch} (files : Extra.KernelStop.usableFiles s.external)
    (held : SessionFile s ch) : (s.external.socket? ch.socket).isSome = true := by
  obtain ⟨f,row,target⟩ := held
  have present := files _ _ row
  rwa [target] at present

/-- Closing or replacing the child's copy can release other sockets. The parent's
descriptor supplies a surviving open file even if both tables referenced the same file. -/
theorem close_dup {h s w tid answers r u es} {ch : SessionFd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 3 ∨ Engine.syscallNumber call.entry.context = 33)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s tid r = .next u es) (stored : KernelFrame.Stored r.kernel u.external)
    (live : ch.live installed s) : (u.external.socket? ch.socket).isSome = true := by
  have facts : FilesKept s.external r.kernel ∧ Extra.KernelStop.usableFiles u.external := by
    rcases nr with close | dup
    · have ready := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
      have member : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := close ▸ (by decide)
      exact ⟨(Handlers.closed ready src.machine.sockets (KernelFrame.callerTargets src.machine call)
        (KernelFrame.ioctlSite src.machine call) member ran).1.replied.files,
        (Extra.KernelStop.close_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting call
          (close ▸ ran) completed).files⟩
    · exact ⟨dup_files src.machine.sockets dup ran,
        (Extra.KernelStop.dup2_reply_step src.extra.stop src.machine src.extra.prefixRest.noStarting call
          (dup ▸ ran) completed).files⟩
  obtain ⟨f,file,tag⟩ := file_after_child_call inv src call child ran facts.1 live
  have files := congrArg KernelData.openFiles stored.fields
  apply present_of_file (ch := ch) facts.2
  exact ⟨f,show u.external.openFiles.openFiles.get? ch.ofd = some f from files ▸ file,tag⟩

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
