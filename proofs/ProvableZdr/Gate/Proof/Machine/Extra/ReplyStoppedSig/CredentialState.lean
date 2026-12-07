import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialCompletion
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialKnown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open LinuxUser LinuxUserProofs

def KnownAt (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → KnownIds t.credentials

theorem transfer {q k u} (frame : TaskCredentials q k u) (old : KnownAt q k) : KnownAt q u := by
  intro t hit
  unfold TaskCredentials at frame
  rw [hit,Option.map_some] at frame
  obtain ⟨t0,found,eq⟩ := Option.map_eq_some_iff.mp frame.symm
  exact eq ▸ old t0 found

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
