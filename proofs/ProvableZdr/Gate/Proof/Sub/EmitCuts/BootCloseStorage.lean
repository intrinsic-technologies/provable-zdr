import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootDescriptorStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.CloseReply

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- The catalog frame omits the NSM log. The last-reference path releases
the file's resources and optionally its VSOCK endpoint. Both keep this log. -/
private theorem releaseLog {k u : KernelData} {file es} (free : VM.NoKvm k)
    (_socks : OnlyVsockSockets k) (accepted : k.releaseOpenFileCheckedE file = .ok (u,es)) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok accepted
  have log := Boot.K2d.released_nsm free file
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · split <;> exact log

theorem closeStorage {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stop : Extra.KernelStop h s) (site : siteAt h s = .boot)
    (transfers : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 3) : SocketStorage h ⟨s,d,u,es⟩ := by
  obtain ⟨a,rfl⟩ := descriptorReply stop seen who (.inl nr)
  have source := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl seen
  rw [who] at source
  obtain ⟨ref,pend,n,_,_⟩ := source
  have number : Engine.syscallNumber ref.entry.context = 3 := BitVec.eq_of_toNat_eq (n.symm.trans nr)
  obtain ⟨tasks,groups⟩ := socketDomains inv mi site transfers machines step seen who (by rw [nr]; decide)
  obtain ⟨images,backing,writes⟩ := descriptorLayout inv mi ref pend (by rw [number]; decide) step
  refine ⟨?_,tasks,groups,images,backing,writes⟩
  obtain ⟨r,ran,done_⟩ := Boot.K2c.reply_run mi ref ref.selected pend step
  have completed := KernelFrame.handler_storage_all mi ref pend ran done_
  apply (congrArg (fun k : KernelData => k.drivers.nsmRequests) completed.fields).trans
  change r.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests
  rw [number] at ran
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := Syscalls.Handler.returning fun args => Syscalls.Files.Close.execute (.decode args)) rfl ran
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  rcases Files.close_run_selected _ inner with same | ⟨t,file,events,_,released⟩
  · rw [sweep (same ▸ mi.pid1.noKvm),same]
  · let k := s.external.modifyFileTable t.fileTable (·.erase
        (Syscalls.Files.Close.Arguments.decode (Engine.syscallArguments ref.entry.context)).descriptor.toNat)
    have free : VM.NoKvm k := ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    have socks : OnlyVsockSockets k := mi.sockets
    have clean := KernelFrame.release_checked_storage free socks released
    rw [sweep clean.free]
    exact releaseLog (k := k) free socks released

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
