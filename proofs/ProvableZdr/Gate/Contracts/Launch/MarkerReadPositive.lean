import ProvableZdr.Gate.Contracts.Launch.ExecPipes
import ProvableZdr.Gate.Contracts.Attempt.History

/-! # `ForkFacts.markerRead`, reduced to the status pipe's queue

The monitor's marker is the bytes of one PID-1 read of the status pipe
(`Contracts.Attempt.marker_read_of_record`). That read returns at least one byte when the queue
it reads is not empty. The queue is not empty after the child's one-byte write and stays so on
every edge up to the read. This module proves the conclusion of `markerRead` from those three
facts about single edges:

* `written`: the status queue is not empty after the child's write edge;
* `frame`: each edge strictly between keeps a nonempty status queue nonempty;
* `positive`: a read of positive capacity on a nonempty queue that returns bytes returns some. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt (MarkerRead returned_count)

namespace ExecPipes

theorem marker_read_positive {m : Model} {h : List Edge} {s : KernelState} (reached : Reached m h s)
    {k d : Nat} {write read : Edge} {status : PipeId} {bytes : ByteArray}
    (writeAt : h[k]? = some write) (readAt : h[k + d + 1]? = some read)
    (written : Llama2c.pipeBytes write.after status ≠ [])
    (frame : ∀ n e, k < n → n < k + d + 1 → h[n]? = some e →
      Llama2c.pipeBytes e.before status ≠ [] → Llama2c.pipeBytes e.after status ≠ [])
    (marker : MarkerRead read status bytes)
    (positive : Llama2c.pipeBytes read.before status ≠ [] → bytes.size ≠ 0) :
    ∃ (edge : Edge) (call : Call) (addr : BitVec 64) (n : Int),
      call.result = some n ∧ 0 < n ∧ returnedBytes edge call addr = some bytes := by
  have bound := (List.getElem?_eq_some_iff.mp readAt).1
  have inside : k + d < h.length := by omega
  have lastAt : h[k + d]? = some h[k + d] := List.getElem?_eq_getElem inside
  have carried := carry_forward reached (fun state => Llama2c.pipeBytes state status ≠ []) d k
    write h[k + d] writeAt lastAt written
    (fun n e low high found => frame n e low (by omega) found)
  have queued : Llama2c.pipeBytes read.before status ≠ [] :=
    reached_adjacent reached lastAt readAt ▸ carried
  obtain ⟨c, _, _, _, _, _, _, _, returned⟩ := marker
  have nonzero := positive queued
  refine ⟨read, c, c.args.arg2, Int.ofNat bytes.size, returned_count returned, ?_, returned⟩
  show (0 : Int) < (bytes.size : Int)
  omega

end ExecPipes
end ProvableZdr.Gate.Proof
