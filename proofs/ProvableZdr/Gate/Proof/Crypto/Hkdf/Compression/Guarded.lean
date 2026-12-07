import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guards00To13
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guards14To27
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guards28To41
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guards42To52
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.GuardedTrace

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Spec.Program Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

theorem guardRegistration : ∀ ins ∈ Decoded.instructions, GuardLink ins := by
  simp only [Decoded.instructions, List.forall_mem_append]
  exact ⟨guards00, guards01, guards02, guards03, guards04, guards05, guards06, guards07,
    guards08, guards09, guards10, guards11, guards12, guards13, guards14, guards15,
    guards16, guards17, guards18, guards19, guards20, guards21, guards22, guards23,
    guards24, guards25, guards26, guards27, guards28, guards29, guards30, guards31,
    guards32, guards33, guards34, guards35, guards36, guards37, guards38, guards39,
    guards40, guards41, guards42, guards43, guards44, guards45, guards46, guards47,
    guards48, guards49, guards50, guards51, guards52⟩

/-- The measured bare guard, ready state and bounded store list are available
at every instruction in a compression block. -/
theorem guardedTrace {start : RamState} {b hash block} (ready : ReadyToStep start)
    (loaded : ProgramLoaded start) (outside : ¬ InProgram b.rip) (pre : BlockPre start hash block) :
    _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b start Decoded.instructions.length
      ((Component.mem (stackPtr start) 288).Covers) :=
  guardedTraceOf guardRegistration ready loaded outside pre

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
