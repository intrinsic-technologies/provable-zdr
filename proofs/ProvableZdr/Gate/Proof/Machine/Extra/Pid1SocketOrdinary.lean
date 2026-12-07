import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketFiles
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

theorem of_entries {k u : KernelData} (prior : Holds k) (files : SocketBack k u)
    (entries : EntriesKept k u)
    (init : ∀ t, k.task? pid1 = some t → ∃ new, u.task? pid1 = some new ∧ new.fileTable = t.fileTable) :
    Holds u := by
  intro id f sid atFile target
  obtain ⟨old,prev,tag⟩ := files _ _ _ atFile target
  obtain ⟨fd,held⟩ := prior _ _ _ prev tag
  simp only [slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at held
  obtain ⟨t,row,tab,atTab,e,atFd,rfl⟩ := held
  obtain ⟨t',now,same⟩ := init t row
  obtain ⟨tab',still,kept,_⟩ := entries t.fileTable fd e ⟨tab,atTab,atFd,Option.isSome_iff_exists.mpr ⟨old,prev⟩⟩
  exact ⟨fd,by simp only [slot,now,same,still,kept,Option.bind_eq_bind,Option.bind_some,Option.pure_def]⟩

theorem quiet {k u : KernelData} (prior : Holds k) (frame : Quiet k u) : Holds u :=
  of_slots prior (socketBack_of_files frame.files) (fun _ _ atFd => by
    simpa only [slot,KernelData.task?,KernelData.fileTable?,frame.tasks,frame.tables] using atFd)

theorem ordinary {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (prior : Holds s.external) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ descriptorMemoryCalls ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ [8,9,42,61,62,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Holds r.kernel := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have common : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by
    rcases member with n | n | n
    · exact (by decide : descriptorMemoryCalls ⊆ closedReplyNumbers) n
    · exact (by decide : [0,1,19,20] ⊆ closedReplyNumbers) n
    · exact (by decide : [8,9,42,61,62,230] ⊆ closedReplyNumbers) n
  have handled := (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) common ran).1
  have ops : DescriptorOps s.external r.kernel := by
    rcases member with n | n | n
    · exact descriptor_memory mi call n ran
    · exact descriptor_transfer mi call n ran
    · exact descriptor_process_calls inv mi call n ran
  refine of_entries prior (socketBack_of_files handled.replied.files) ops.entries ?_
  intro t was
  obtain ⟨new,now,_⟩ := Option.map_eq_some_iff.mp (handled.ready ready).init
  obtain ⟨source,row,_,table,_⟩ := handled.replied.tasks _ _ now
  cases Option.some.inj (row.symm.trans was)
  exact ⟨new,now,table⟩

theorem completed {s u : KernelState} {tid es r} (prior : Holds r.kernel)
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Holds u.external :=
  of_exact prior (ForkHistory.Pid1FdsEq.TablesOpenEq.completeSyscall ready noRestore done_)

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
