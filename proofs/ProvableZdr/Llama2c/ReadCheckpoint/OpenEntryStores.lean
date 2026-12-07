import ProvableZdr.Llama2c.ReadCheckpoint.Plan

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs

/-- The callee sees the return PC and mode literal installed by block zero. -/
abbrev atFopen (c : Call) : Call := ⟨fopenArgs c.args, entryStore c⟩

def entryOffsets : List Nat := [8,16,24,32,40,48,80,96]

def entryWrites (c : Call) : List Range :=
  entryOffsets.map (fun k => (c.rsp - BitVec.ofNat 64 k, 8))

theorem entryFrame (c : Call) : KeptBytes c.mem (entryStore c) (entryWrites c) := by
  let wr (m : KernelData) (k : Nat) (v : BitVec 64) := KeptBytes.store m (c.rsp - BitVec.ofNat 64 k) v
  exact (((((((wr _ 8 _).trans (wr _ 16 _)).trans (wr _ 24 _)).trans (wr _ 32 _)).trans
    (wr _ 40 _)).trans (wr _ 48 _)).trans (wr _ 80 _)).trans (wr _ 96 _)

end ProvableZdr.Llama2c.ReadCheckpoint
