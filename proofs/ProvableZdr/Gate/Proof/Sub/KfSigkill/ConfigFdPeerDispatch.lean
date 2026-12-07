import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeer
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The syscall catalog's driver release after a returning operation preserves the socket table. -/
theorem dispatch_framed {F : KernelData → Prop} {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (finishFrame : ∀ {m u : KernelData}, F m → u.sockets = m.sockets → F u)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → F mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : F r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,wrapped,finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok wrapped
  have old := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t,c1,lookup,tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_,c2,sweep,tail⟩ := run_bind_ok tail
    have finish := (Prod.mk.inj (Except.ok.inj tail)).2
    exact finish ▸ (finishFrame old (Files.driver_frame sweep).1)
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ old

theorem dispatch_connected {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → ConnectedSurvivors k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ConnectedSurvivors k r.kernel :=
  dispatch_framed which (fun old eq => old.finish eq) body ran

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
