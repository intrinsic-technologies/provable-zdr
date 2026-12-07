import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Description

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- The final node of the archived read chain identifies the exact residual
queue and the actual edge whose post-state contains it. -/
theorem lastReadQueue {edges id initial reads} (chain : ReadChain edges id initial reads)
    {j bs} (last : reads.getLast? = some (j,bs)) :
    ∃ e, edges[j]? = some e ∧ Llama2c.pipeBytes e.after id = unreadQueue initial reads := by
  induction chain with
  | nil => cases last
  | @read idx bytes e before after rest hit _ new consume _ tail ih =>
    have drop : before.drop bytes.size = after := by
      rw [consume]
      have len : bytes.toList.length = bytes.size := by rw [packed_list,Array.length_toList]; rfl
      rw [←len,List.drop_left]
    cases rest with
    | nil =>
      have same : (idx,bytes) = (j,bs) := Option.some.inj last
      cases same
      exact ⟨e,hit,by simpa [unreadQueue,drop] using new⟩
    | cons more t =>
      have last' : (more :: t).getLast? = some (j,bs) := last
      obtain ⟨z,atZ,remaining⟩ := ih last'
      exact ⟨z,atZ,by simpa only [unreadQueue,drop] using remaining⟩

/-- With no earlier output read, the initial projection cut still gives the
queue at the source of this read. -/
def QueueBeforeFirstRead : Prop := ∀ {h w e i q c n id bs}, OutputInput h w e i q c n id bs →
  ∀ {run r}, childProjection (history h) q = some run → AttemptDrain (history h) q run r →
    drainReads (history h) q r id = [] → Llama2c.pipeBytes e.before id = cutQueue run

/-- The interval following the final recorded read leaves its residual output
queue intact up to this new read. -/
def QueueAfterLastRead : Prop := ∀ {h w e i q c n id bs}, OutputInput h w e i q c n id bs →
  ∀ {run r}, childProjection (history h) q = some run → AttemptDrain (history h) q run r →
  ∀ {j chunk z}, (drainReads (history h) q r id).getLast? = some (j,chunk) →
    (attemptEdges (history h) q)[j]? = some z →
    Llama2c.pipeBytes e.before id = Llama2c.pipeBytes z.after id

theorem outputUnreadSuffix_of_last (first : QueueBeforeFirstRead) (later : QueueAfterLastRead) : OutputUnreadSuffix := by
  intro h w e i q c n id bs input run r proj old
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  have chain := sink ▸ old.chain
  cases last : (drainReads (history h) q r id).getLast? with
  | none =>
    have noReads := List.getLast?_eq_none_iff.mp last
    exact noReads ▸ first input proj old noReads
  | some pair =>
    obtain ⟨j,chunk⟩ := pair
    obtain ⟨z,hit,eq⟩ := lastReadQueue chain last
    exact (later input proj old last hit).trans eq

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
