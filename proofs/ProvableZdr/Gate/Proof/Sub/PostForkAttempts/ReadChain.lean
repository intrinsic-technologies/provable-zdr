import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadWindow
import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- Relative index of the exact wait4 which populated this active attempt's status. -/
theorem priorWait {h s w i q tid} (inv : Invariant installed h s w) (active : Active h i q)
    (child : q.child = some tid) (waited : q.waited.isSome = true) :
    ∃ k < (attemptEdges (history h) q).length, ∃ e c, (attemptEdges (history h) q)[k]? = some e ∧
      e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧
      c.result = some (Int.ofNat tid.val) := by
  obtain ⟨st,atSt⟩ := Option.isSome_iff_exists.mp waited
  have record :=  (Contracts.Attempt.recAt_monitor installed (history h)).1
  have finish := record.open_ i q active.1 active.2
  obtain ⟨j,e,c,_,_,begin,_,_,found,call,who,nr,atTid,result,arg,_⟩ := (record.wit i q active.2).waited st atSt
  cases Option.some.inj (child.symm.trans atTid)
  have lt := (List.getElem?_eq_some_iff.mp found).1
  let k := j - (q.beginAt + 1)
  have sum : q.beginAt + 1 + k = j := by dsimp [k]; omega
  have win : attemptEdges (history h) q = h.drop (q.beginAt + 1) := by
    simp [attemptEdges,finish,List.take_of_length_le (Nat.le_succ h.length)]
  have pos : (attemptEdges (history h) q)[k]? = some e := by
    rw [win,List.getElem?_drop,sum]; exact found
  exact ⟨k,(List.getElem?_eq_some_iff.mp pos).1,e,c,pos,call,who,nr,arg,result⟩

/-- Unread bytes after the indexed reads of a frozen projection. -/
def unreadQueue (queue : List UInt8) : List (Nat × ByteArray) → List UInt8
  | [] => queue
  | (_,bytes) :: tail => unreadQueue (queue.drop bytes.size) tail

/-- Append a physical read to the old chain, using the agreement of the current queue
with the unread suffix after the earlier chunks. -/
theorem appendRead {edges sink initial reads} (old : ReadChain edges sink initial reads)
    {e : Edge} {bs : ByteArray}
    (atRead : Llama2c.pipeBytes e.before sink = unreadQueue initial reads)
    (consume : Llama2c.pipeBytes e.before sink = bs.toList ++ Llama2c.pipeBytes e.after sink)
    (empty : bs.size = 0 → Llama2c.pipeBytes e.after sink = []) :
    ReadChain (edges ++ [e]) sink initial (reads ++ [(edges.length,bs)]) := by
  induction old with
  | nil =>
    exact .read (by simp) atRead rfl (atRead.symm.trans consume) empty (.nil _)
  | @read j chunk x before after tail atEdge was now consumed eof rest ih =>
    have drop : before.drop chunk.size = after := by
      rw [consumed]
      have len : chunk.toList.length = chunk.size := by rw [packed_list, Array.length_toList]; rfl
      rw [← len,List.drop_left]
    refine .read ((privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.extended_pos) atEdge)
      was now consumed eof ?_
    exact ih (by simpa only [unreadQueue,drop] using atRead)

theorem drainReads_append {a b q r sink e bs}
    (edges : attemptEdges b q = attemptEdges a q ++ [e]) (hit : sinkRead? r sink e = some bs) :
    drainReads b q r sink = drainReads a q r sink ++ [((attemptEdges a q).length,bs)] := by
  simp [drainReads,edges,List.zipIdx_append,hit]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
