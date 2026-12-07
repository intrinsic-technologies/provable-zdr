import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.Calls.Code

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase ReaderStatics readerSp)

private theorem slotWord {l ds0 v} (rsp : word v 4 = readerSp l ds0 - 88) :
    word v 4 - 8 = readerSp l ds0 - 96 := by
  rw [rsp]; bv_omega

theorem slotToNat {l ds0 s} (statics : ReaderStatics l ds0 s) :
    (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 := by
  have hfloor := statics.floor
  have hlt : (readerSp l ds0).toNat < 2 ^ 64 := (readerSp l ds0).isLt
  bv_omega

/-- The 8-byte call-push slot `[sp0 - 96, sp0 - 88)` shares a 4096-byte page
    with `sp0 - 97` (the top byte of the writable 2208-byte stack window)
    because `sp0 % 16 = 8`, and lies above `0x419000` (above all code bytes). -/
theorem pushWritable {l ds0 s} (statics : ReaderStatics l ds0 s) :
    Writable Img.code s.external (readerSp l ds0 - 96) 8 := by
  obtain ⟨above, win, habove⟩ := statics.window
  have hnat := slotToNat statics
  have hfloor := statics.floor
  have halign := statics.align
  have hlim : (readerSp l ds0 - 96).toNat + 8 ≤ Memory.userLimit := by
    have := win.high; omega
  refine ⟨hlim, ?_, ?_⟩
  · obtain ⟨mp, found, perm⟩ := win.write.2.1 2207 (by decide)
    intro i hi
    refine ⟨mp, ?_, perm⟩
    change (Memory.space s.external).mapping? (((readerSp l ds0 - 96).toNat + i) / 4096) = some mp
    change (Memory.space s.external).mapping?
      ((((readerSp l ds0 - 96) - BitVec.ofNat 64 2208).toNat + 2207) / 4096) = some mp at found
    have hbase := win.base
    have hlow := win.low
    have hpage : ((readerSp l ds0 - 96).toNat + i) / 4096 =
        (((readerSp l ds0 - 96) - BitVec.ofNat 64 2208).toNat + 2207) / 4096 := by
      rw [hbase]; omega
    rw [hpage]
    exact found
  · intro x hx
    obtain ⟨_, xhi⟩ := code_bounds x hx
    have xlim : x.1.toNat + 1 ≤ Memory.userLimit := by
      unfold Memory.userLimit; omega
    exact win.injective.apart xlim hlim (Or.inl (by change x.1.toNat + 1 ≤ (readerSp l ds0 - 96).toNat; omega))

theorem diagnosticCommon {l ds0 H0 ph ds s v}
    (frame : ReaderFrame l ds0 H0 ph ds s) (rsp : word v 4 = readerSp l ds0 - 88)
    (fs : word v 53 = 0x418078) :
    DiagnosticCommon v s.external := by
  have hslot := slotWord rsp
  have hnat := slotToNat frame.statics
  refine ⟨?_, ?_, ?_, fs, frame.statics.tls⟩
  · rw [hslot]; exact frame.statics.window
  · rw [hslot]; exact pushWritable frame.statics
  · rw [hslot, hnat]; have := frame.statics.floor; omega

theorem diagnosticMessage {l ds0 H0 ph ds s v msgLen}
    (frame : ReaderFrame l ds0 H0 ph ds s) (rsp : word v 4 = readerSp l ds0 - 88)
    (df : v[22].get 1 = 0) (table : Llama2c.Main.Exit.ExitFileTable [] s.external)
    (short : msgLen ≤ 22) :
    DiagnosticMessage l v s msgLen := by
  have hslot := slotWord rsp
  have hnat := slotToNat frame.statics
  refine ⟨table, frame.statics.stderrPtr, frame.statics.errnoWrite, df, ?_, ?_⟩
  · rw [hslot, hnat]; have := frame.statics.top; omega
  · have hsink : (Spec.Llama2c.pipeBytes s l.ports.sink).length = 0 := by
      simp [frame.statics.noOutput.sink]
    have hmax : 22 ≤ Spec.Llama2c.outMax := by decide
    omega

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
