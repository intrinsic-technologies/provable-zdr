import ProvableZdr.Gate.Proof.Sub.SealSite.PlainReadTail

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
open ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

/-- The output pipe's EOF supplies the waiting phase and the seal of the collected record. -/
theorem Coll.eof {h : List Edge} {e : Edge} {keys : Keys} {j r t : Nat} {q : Attempt}
    {c : Call} {id : PipeId} {bytes marker : ByteArray} {k : Int} {status : UInt32}
    (coll : Coll h keys j r t q) (silent : Silent h e c t q) (nr : c.nr = 0)
    (result : c.result = some 0) (read : SinkRead e c q 0 id bytes)
    (output : q.pipes[1]? = some id) (open_ : q.drained = false)
    (marked : q.marker = some marker) (killed : q.kill = some k) (code : k = 0 ∨ k = -3)
    (waited : q.waited = some status) :
    ∃ f, W keys j r f (monAt installed (h ++ [e])) ∧
      sealRep keys j (frameOf (observedEnding status marker[0]?) q.output) = some f := by
  obtain ⟨f, sealed⟩ := sealRep_collecting coll.phase
    (frameOf_size (observedEnding status marker[0]?) q.output)
  have outcome := eof_read_outcome silent nr result read output open_ marked rfl killed code waited
  refine ⟨f, ?_, sealed⟩
  unfold W
  rw [outcome.session_fed]
  exact step_engine coll.phase sealed

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
