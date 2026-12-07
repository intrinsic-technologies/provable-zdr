import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketCalls
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketFiles

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KfSigkill.ConfigFd Extra.KernelStop

/-- Only the socket case of usableFiles is needed after the final driver sweep. -/
def SocketBacked (k : KernelData) : Prop :=
  ∀ id file sid, k.openFiles.openFiles.get? id = some file → file.target = .socket sid →
    (k.socket? sid).isSome = true

theorem backed_of_files {k : KernelData} (valid : usableFiles k) : SocketBacked k := by
  intro id f sid row target
  have held := valid id f row
  rwa [target] at held

/-- If the table changes, all open socket descriptions still name live sockets. -/
def ReleaseResult (k u : KernelData) : Prop := u.sockets = k.sockets ∨ SocketBacked u

theorem releaseSource {h s} (src : SourceFacts h s) : ReleaseTables s.external :=
  ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,src.machine.sockets,src.machine.pid1.noKvm⟩

theorem releaseGrowth {k v} (g : KernelFrame.Grows k v) (valid : ReleaseTables k) : ReleaseTables v := by
  apply g.induct_state valid
  intro _ _ _ _ _ _ old
  unfold StackGrowth.grow
  split <;> exact old.frame rfl rfl rfl rfl

theorem ReleaseResult.rebase {k m u : KernelData} (same : m.sockets = k.sockets)
    (next : ReleaseResult m u) : ReleaseResult k u := next.imp (·.trans same) id

theorem ReleaseResult.finish {k m u : KernelData} (result : ReleaseResult k m)
    (same : u.sockets = m.sockets) (files : FilesKept m u) : ReleaseResult k u := by
  rcases result with eq | backed
  · exact .inl (same.trans eq)
  · right
    intro n f sid row target
    obtain ⟨f',old,tag⟩ := Pid1SocketFiles.socketBack_of_files files n f sid row target
    simpa only [KernelData.socket?,same] using backed n f' sid old tag

theorem ReleaseResult.present {s u : KernelState} {ch : SessionFd} (result : ReleaseResult s.external u.external)
    (live : ch.live installed s) (file : SessionFile u ch) : (u.external.socket? ch.socket).isSome = true := by
  rcases result with same | backed
  · obtain ⟨_,sock,_,row,_⟩ := live_peer live
    simpa only [KernelData.socket?,same] using (Option.isSome_of_eq_some row)
  · obtain ⟨f,row,tag⟩ := file
    exact backed _ f _ row tag

theorem dispatchRelease {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → ReleaseResult k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ReleaseResult k r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,wrapped,finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok wrapped
  have prior := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t,c1,lookup,tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_,c2,sweep,tail⟩ := run_bind_ok tail
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ prior.finish (Files.driver_frame sweep).1
      (Resume.Quiets.driver _ sweep).files
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ prior

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
