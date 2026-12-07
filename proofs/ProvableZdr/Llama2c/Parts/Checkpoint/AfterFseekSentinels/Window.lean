import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

namespace AfterFseekSentinels

/-- Offsets below the library entry RSP for the two prompt bytes. -/
theorem carry {l ds0 k m}
    (old : ReaderSentinels l ds0 k)
    (keep : ∀ d : Nat, 1097 ≤ d → d ≤ 1609 →
      let p := readerSp l ds0 - 96 - BitVec.ofNat 64 d
      memLoad m p 8 = memLoad k p 8) : ReaderSentinels l ds0 m := by
  have first (s : BitVec 64) : s + 24 - 1729 = s - 96 - BitVec.ofNat 64 1609 := by bv_omega
  have second (s : BitVec 64) : s + 24 - 1217 = s - 96 - BitVec.ofNat 64 1097 := by bv_omega
  constructor
  · rw [first, keep 1609 (by decide) (by decide), ← first]; exact old.first
  · rw [second, keep 1097 (by decide) (by decide), ← second]; exact old.second

theorem errnoApart {l ds0 H0 ph ds s} (frame : ReaderFrame l ds0 H0 ph ds s)
    {d n : Nat} (hd : d ≤ 1609) (hn : n ≤ 8) :
    Apart s.external (readerSp l ds0 - 96 - BitVec.ofNat 64 d) n 0x4180ac 4 := by
  obtain ⟨above, w, ha⟩ := frame.statics.window
  have floor := frame.statics.floor
  have sp : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
    rsp_sub_toNat (k := 96) (by omega)
  apply w.apartOut (by omega) (by omega) (by decide)
  right
  rw [sp]
  change 0x4180ac + 4 ≤ _
  omega

end AfterFseekSentinels
end ProvableZdr.Llama2c.Parts.Checkpoint
