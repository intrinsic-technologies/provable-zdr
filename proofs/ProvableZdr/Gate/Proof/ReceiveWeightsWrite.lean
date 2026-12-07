import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser

/-- The file provenance obligation for the descriptor loaded by the
WEIGHTS write loop at 0x4031cb and passed to the wrapper at 0x4031e9. -/
def WeightsFileDescriptor (e : Edge) (c : Call) : Prop :=
  ∃ f, e.callFile c = some f ∧ f.target = .file 7

/-- The WEIGHTS write obeys the syscall and model-writer policies for
every return count, including an interrupted or short write. -/
theorem weights_write_policy {e : Edge} {c : Call} (call : e.call = some c)
    (parent : c.tid = pid1) (nr : c.nr = 1) (descriptor : WeightsFileDescriptor e c) :
    ModelWriter e ∧ permittedCall installed e c := by
  refine ⟨⟨c,call,parent,.inr ⟨nr,descriptor⟩⟩,?_⟩
  obtain ⟨actual,found,target⟩ := descriptor
  simp [permittedCall,parent,nr,found,target]

/-- The last chunk is shorter. The bound includes short writes at a
nonzero cursor and uses the actual admitted count. -/
theorem weights_write_end_bound {j cursor position requested admitted : Nat}
    (index : j < chunkCount) (offset : position = j * chunkSize 0 + cursor)
    (remaining : cursor + requested ≤ chunkSize j) (count : admitted ≤ requested) :
    position + admitted ≤ 7160348928 := by
  have stride : chunkSize 0 = 1048576 := rfl
  rw [offset,stride]
  by_cases last : j + 1 = chunkCount <;>
    simp [chunkSize,last] at remaining <;> unfold chunkCount at * <;> omega

end ProvableZdr.Gate.Proof.Receive
