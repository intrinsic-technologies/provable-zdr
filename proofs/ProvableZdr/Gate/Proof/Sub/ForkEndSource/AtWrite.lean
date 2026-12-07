import ProvableZdr.Gate.Proof.Sub.ForkEndSource.ThreePipes

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- Only these four slots are needed after the input writer is closed. -/
theorem ForkEnds.keep {s t input output status} («ends» : ForkEnds s input output status)
    (keep : ∀ {n f id}, n ∈ [2,4,5,7] → descriptorFile? s pid1 n = some f → f.target = .pipe id →
      descriptorFile? t pid1 n = some f) : ForkEnds t input output status :=
  ⟨keep (n := 2) (by decide) ends.stdin rfl,keep (n := 4) (by decide) ends.outputReader rfl,
   keep (n := 5) (by decide) ends.outputWriter rfl,keep (n := 7) (by decide) ends.statusWriter rfl,ends.separate⟩

theorem forkEnds_at_inputWrite {h s w f input fd count keys i q output status}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (row : (monAt installed h).attempts[i]? = some q) (size : q.pipes.size = 3)
    (pi : q.pipes[0]? = some input) (po : q.pipes[1]? = some output) (ps : q.pipes[2]? = some status) :
    ForkEnds s input output status := by
  obtain ⟨pre,e,tail,a,_,cut,_,_,dec,pend,ok,keep⟩ := thirdPipe_at_write inv src head cont write
  have «ends» := ends_after_third inv src cut dec pend ok (keep.session ▸ phase) (keep.attempts ▸ row)
    size pi po ps
  exact ends.keep fun _ old target => keep.files old target

end ProvableZdr.Gate.Proof.Sub.ChildSetup
