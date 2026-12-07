import Hkdf.Proofs.Common.SHA256.Entry.Initialize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Output

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

private theorem endRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? end_pointer_correctRows := by
  check_block_rows end_pointer_correctRows

private theorem wordRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? load_words_correctRows := by
  check_block_rows load_words_correctRows

private theorem stateRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? state_pointer_correctRows := by
  check_block_rows state_pointer_correctRows

private theorem restoreTrace {initial current : RamState} {b original hash input index count}
    (pre : CompressionPre initial b original input count) (state : LoopState initial current hash index count)
    (pc : current.RIP = 0x2000bda4) (allowed : BitVec 64 → Prop) :
    _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b current 1 allowed := by
  let row := (HkdfBody.table.lookup 0x2000bda4).get (by decide +kernel)
  have found : HkdfBody.table.lookup 0x2000bda4 = some row := (Option.some_get _).symm
  have readable := state.toFrameState.stackOffset_readable pre (offset := 192) (len := 8) (by decide)
  have guard : row.ramGuard current := ⟨pc, readable.low, readable.mem⟩
  apply _root_.Crypto.StoreTrace.one (ws := (row.ramEffect current).writes)
  · simp [BodyTable.guardedRamWrites?, pc, found, supportedMachine_readyToStep state.machine, guard]
  · rintro a ⟨w, hw, hit⟩
    change w ∈ [_] at hw
    cases List.mem_singleton.mp hw
    exact hit.elim

/-- Starting immediately after the six saves and allocation, the nonempty
compression path initializes its pointers, runs every round and loop branch,
restores the output pointer and writes the eight resulting chaining words. -/
theorem callBodyTrace {initial : RamState} {b hash input count}
    (pre : CompressionPre initial b hash input count) (positive : 0 < count) :
    ∃ start final, Advances b 9 initial start ∧
      Advances b (14 + (Decoded.instructions.length+3)*count + 1 + 8) start final ∧
      final.RIP = 0x2000bdc7 ∧ FrameState initial final ∧
      HashStateAt final (initial.regValue .rdi) (compressBlocks hash input) ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b start
        (14 + (Decoded.instructions.length+3)*count + 1 + 8)
        (fun a => (Stack.region initial 336).Contains a.toNat ∨
          (Component.mem (initial.regValue .rdi) 32).Covers a) := by
  obtain ⟨start, first, saves, setup, setupTrace, enter, live⟩ :=
    entry_initialize_traced pre positive _ endRows wordRows stateRows
  obtain ⟨last, rounds, exit, finalState, roundTrace⟩ := loopTrace pre (Nat.zero_add count) enter live positive
  obtain ⟨copy, restore, restored, atCopy⟩ := restore_output_pointer pre finalState exit
  obtain ⟨final, stores, frame, atEnd, words, output⟩ := outputTrace pre restored atCopy
  have inputCount : input.size / 64 = count := by rw [pre.inputSize]; omega
  refine ⟨start, final, saves, ((setup.trans rounds).trans restore).trans stores, atEnd, frame,
    by simpa only [compressBlocks, inputCount] using words, ?_⟩
  have body := setupTrace.append setup roundTrace
  let allowed := fun (a : BitVec 64) => (Stack.region initial 336).Contains a.toNat ∨
    (Component.mem (initial.regValue .rdi) 32).Covers a
  have bounded := body.mono (allowed' := allowed) (fun _ h => Or.inl h)
  have restoredTrace := bounded.append (setup.trans rounds) (restoreTrace pre finalState exit _)
  exact restoredTrace.append ((setup.trans rounds).trans restore) (output.mono (fun _ h => Or.inr h))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
