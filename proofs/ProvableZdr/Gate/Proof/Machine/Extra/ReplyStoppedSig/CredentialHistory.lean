import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialStep
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs ChildTrack CredentialLifetime

private theorem walk_known {base : List Edge} {tid p start tail ph s}
    (walk : Walk rules tid p start tail ph s) (born : KnownAt tid start.external)
    (archive : ∀ {xs e rest}, tail = xs ++ e :: rest →
      ∃ w, Invariant installed (base ++ xs) e.before w ∧ SourceFacts (base ++ xs) e.before ∧
        outstandingChild (base ++ xs) = some tid) : KnownAt tid s.external := by
  induction walk with
  | born => exact born
  | @step xs a b e prev edge change held ih =>
    obtain ⟨w,inv,src,index⟩ := archive (xs := xs) (e := e) (rest := []) rfl
    apply CredentialLifetime.step inv src index _ edge
    apply ih
    intro early x post cut
    apply archive (rest := post ++ [e])
    simp [cut]

/-- The saved group ID and both capability knowledge flags survive the entire incarnation
from the recorded fork to this pending syscall. -/
theorem knownIds_at_pending {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid) : KnownIds call.task.credentials := by
  have found := (pendingSyscall_lookup call).2.1
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation src.extra.childTrack
    inv.endpoint.refined.lifetime.domain other found
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have fork := (CallSetup.last_segment (cut ▸ inv.reached)).1
  obtain ⟨task,row,known⟩ := knownIds_at_birth birth prior origin fork
  apply walk_known (base := pre ++ [f]) walk _ _ _ found
  · intro t hit
    cases Option.some.inj (row.symm.trans hit)
    exact known
  · intro xs e rest split
    have cut' : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨v,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut'
    exact ⟨v,before,facts,by simpa [split] using live xs.length (by simp [split])⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
