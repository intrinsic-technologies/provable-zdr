import Hkdf.Proofs.Common.SHA256.Return.Epilogue
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Call

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

private theorem epilogueRow {s : RamState} (j : Fin 8) (atStep : EpilogueAt j s) :
    ∃ ws, HkdfBody.table.guardedRamWrites? s = some ws ∧ ∀ a, ¬ _root_.Crypto.WritesByte ws a := by
  obtain ⟨pc, rd, read, target⟩ := atStep
  have present : ∀ n : Fin 8, (HkdfBody.table.lookup (epiloguePC n).toNat).isSome := by decide +kernel
  let row := (HkdfBody.table.lookup (epiloguePC j).toNat).get (present j)
  have found : HkdfBody.table.lookup (epiloguePC j).toNat = some row := (Option.some_get _).symm
  have checked : row.ramGuard s ∧ (∀ a, ¬ _root_.Crypto.WritesByte (row.ramEffect s).writes a) := by
    rcases j with ⟨j,hj⟩
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    case inl.left => exact pc
    case inr.inr.inr.inr.inr.inr.inr.left =>
      change DataRetPre 0x2000bdd8 s
      exact ⟨⟨pc, (read (by exact of_decide_eq_true rfl)).readable⟩, inProgram_low (target rfl)⟩
    all_goals try
      apply (show ∀ {pc : BitVec 64}, s.RIP = pc → MemReadable s (stackPtr s) 8 → DataPopPre pc s from
        fun ip canRead => ⟨ip, canRead.readable⟩) pc (read (by exact of_decide_eq_true rfl))
    all_goals
      rintro a ⟨w, hw, hit⟩
      first | (change w ∈ [_,_] at hw; rcases List.mem_cons.mp hw with rfl | tail
               · exact hit.elim
               · cases List.mem_singleton.mp tail; exact hit.elim)
            | (cases List.mem_singleton.mp hw; exact hit.elim)
  exact ⟨_, by simp [BodyTable.guardedRamWrites?, pc, found, rd, checked.1], checked.2⟩

/-- The same registered RET serves both the early exit and the full epilogue. -/
theorem epilogueReturnRow {s : RamState} (pc : s.RIP = 0x2000bdd8) (ready : ReadyToStep s)
    (readable : MemReadable s (stackPtr s) 8) (target : InProgram (stackTop s)) :
    ∃ ws, HkdfBody.table.guardedRamWrites? s = some ws ∧ ∀ a, ¬ _root_.Crypto.WritesByte ws a :=
  epilogueRow ⟨7, by decide⟩ ⟨pc, ready, fun _ => readable, fun _ => target⟩

/-- The add, six pops and return use the saved stack cells. Every decoded row has
its guard and all eight steps leave RAM unchanged. -/
theorem epilogueTrace {initial s : RamState} {b hash input count} (pre : CompressionPre initial b hash input count)
    (state : FrameState initial s) (execution : ∃ n, Advances b n initial s) (pc : s.RIP = 0x2000bdc7) :
    ∃ final, Advances b 8 s final ∧ CalleeResult initial final b 32 336 ∧ final.external = s.external ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s 8 (fun _ => False) := by
  obtain ⟨atRow, final, steps, result, mem⟩ := compression_epilogue_observed pre state execution pc
  exact ⟨final, steps, result, mem, fun j hj => (atRow ⟨j,hj⟩).map (fun _ => epilogueRow ⟨j,hj⟩)⟩

/-- From the end of allocation through the callee return, the nonempty SHA
invocation has a guarded trace at every tick and its original hash result. -/
theorem nonemptyAfterAllocation {initial : RamState} {b hash input count}
    (pre : CompressionPre initial b hash input count) (positive : 0 < count) :
    ∃ start final, Advances b 9 initial start ∧
      Advances b (14 + (Decoded.instructions.length+3)*count + 1 + 8 + 8) start final ∧
      CompressionResult initial final b hash input ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b start
        (14 + (Decoded.instructions.length+3)*count + 1 + 8 + 8)
        (fun a => (Stack.region initial 336).Contains a.toNat ∨ (Component.mem (initial.regValue .rdi) 32).Covers a) := by
  obtain ⟨start, tail, saves, run, pc, frame, words, body⟩ := callBodyTrace pre positive
  obtain ⟨final, restore, result, mem, trace⟩ := epilogueTrace pre frame ⟨_, saves.trans run⟩ pc
  refine ⟨start, final, saves, run.trans restore, ⟨result, words.1, ?_⟩, body.append run (trace.mono (fun _ h => h.elim))⟩
  intro i hi
  rw [mem]
  exact words.2 i hi

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
