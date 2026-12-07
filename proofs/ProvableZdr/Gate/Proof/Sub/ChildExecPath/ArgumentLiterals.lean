import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Bytes
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra

/-- The gate supplies all twelve argv strings and the empty environment vector
from this interval of its read-only segment. The last address includes padding
for the kernel's eight-byte string access check. -/
def ArgumentLiterals (s : KernelState) (tid : Tid) : Prop :=
  ∀ i : Fin 0x60, taskByte s tid (0x4070d8+i.val) = some (Qemu.image.byte (0x2a0d8+i.val))

def argAddress (i : Fin 12) : Nat :=
  ([0x40710d,0x4070ef,0x407112,0x407115,0x407118,0x40711b,0x407120,0x407123,
    0x407125,0x407128,0x40712a,0x40712d] : List Nat)[i.val]'i.isLt

def argText (i : Fin 12) := Llama2c.releaseArgv[i.val]'i.isLt

theorem ArgumentLiterals.fork {h s w u es answers tid args} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : ArgumentLiterals u tid := by
  intro i
  have byte := fork_rodata_byte (off := 0xd8+i.val) inv src step seen above (by omega)
  simpa only [← Nat.add_assoc] using byte

theorem ArgumentLiterals.string {s tid} (old : ArgumentLiterals s tid) (i : Fin 12) :
    taskBytes s tid (argAddress i) (argText i ++ [0]) := by
  have positions : ∀ i : Fin 12, 0x4070d8 ≤ argAddress i ∧ argAddress i + (argText i).length + 1 ≤ 0x407138 := by decide +kernel
  have literal : ∀ i : Fin 12, ∀ j : Fin (argText i ++ [0]).length,
      Qemu.image.byte (0x2a0d8 + (argAddress i+j.val-0x4070d8)) = (argText i ++ [0])[j.val] := by decide +kernel
  intro j hj
  obtain ⟨lo,hi⟩ := positions i
  have small : j < (argText i).length + 1 := by simpa using hj
  let off : Fin 0x60 := ⟨argAddress i+j-0x4070d8,by omega⟩
  have read := (old off).trans (congrArg some (literal i ⟨j,hj⟩))
  rwa [show 0x4070d8 + off.val = argAddress i+j by unfold off; dsimp only; omega] at read

theorem ArgumentLiterals.environment {s tid} (old : ArgumentLiterals s tid) :
    taskBytes s tid 0x4070d8 (leBytes 8 0) := by
  intro j hj
  change j < 8 at hj
  have zero : ∀ j : Fin 8, Qemu.image.byte (0x2a0d8+j.val) = (leBytes 8 0)[j.val] := by decide +kernel
  exact (old ⟨j,by omega⟩).trans (congrArg some (zero ⟨j,hj⟩))

theorem ArgumentLiterals.of_reads {s u tid} (old : ArgumentLiterals s tid)
    (read : ∀ i : Fin 0x60, taskByte u tid (0x4070d8+i.val) = taskByte s tid (0x4070d8+i.val)) :
    ArgumentLiterals u tid := fun i => (read i).trans (old i)

def literalStoreApart (a : BitVec 64) (n : Nat) : Prop :=
  ∀ j : Fin n, let offset := (a + BitVec.ofNat 64 j.val).toNat % BackingStore.pageSize
    offset < 0xd8 ∨ 0x138 ≤ offset

theorem ArgumentLiterals.store {s u : KernelState} {tid addr n} (old : ArgumentLiterals s tid) (v : BitVec n)
    (write : u.external = X86Proofs.memStore s.external addr v) (apart : literalStoreApart addr (n/8)) :
    ArgumentLiterals u tid := by
  apply old.of_reads
  intro i
  apply taskByte_word_apart v write
  intro j
  have off : (0x4070d8+i.val) % BackingStore.pageSize = 0xd8+i.val :=
    (by decide +kernel : ∀ k : Fin 0x60, (0x4070d8+k.val) % BackingStore.pageSize = 0xd8+k.val) i
  rw [off]
  rcases apart j with lo | hi <;> omega

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
