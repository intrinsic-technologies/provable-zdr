import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.Calls.Code

/-! Helpers translating `ReaderFrame` + `ReaderBlockEntry` (+ block-specific
    premises) into `Llama2c.ReadCheckpoint.DiagnosticEntry` for the diagnostic exits
    `checkpointExitB24` through `checkpointExitB29`. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase ReaderStatics ReaderBlockEntry ReaderExtra readerSp)

theorem slotWord {l ds0 v} (regs : ReaderBlockEntry l ds0 v) :
    word v 4 - 8 = readerSp l ds0 - 96 := by
  rw [regs.rsp]; bv_omega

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
    exact win.injective.apart xlim hlim (Or.inl (by dsimp only; omega))

theorem diagnosticCommon {l ds0 H0 ph ds s v}
    (frame : ReaderFrame l ds0 H0 ph ds s) (regs : ReaderBlockEntry l ds0 v) :
    DiagnosticCommon v s.external := by
  have hslot := slotWord regs
  have hnat := slotToNat frame.statics
  refine ⟨?_, ?_, ?_, regs.fs, frame.statics.tls⟩
  · rw [hslot]; exact frame.statics.window
  · rw [hslot]; exact pushWritable frame.statics
  · rw [hslot, hnat]; have := frame.statics.floor; omega

theorem diagnosticMessage {l ds0 H0 ph ds s v msgLen}
    (frame : ReaderFrame l ds0 H0 ph ds s) (regs : ReaderBlockEntry l ds0 v)
    (df : v[22].get 1 = 0) (table : Llama2c.Main.Exit.ExitFileTable [] s.external)
    (short : msgLen ≤ 22) :
    DiagnosticMessage l v s msgLen := by
  have hslot := slotWord regs
  have hnat := slotToNat frame.statics
  refine ⟨table, frame.statics.stderrPtr, frame.statics.errnoWrite, df, ?_, ?_⟩
  · rw [hslot, hnat]; have := frame.statics.top; omega
  · have hsink : (Spec.Llama2c.pipeBytes s l.ports.sink).length = 0 := by
      simp [frame.statics.noOutput.sink]
    have hmax : 22 ≤ Spec.Llama2c.outMax := by decide
    omega

theorem b24Entry {l ds0 H0 fp H ds s v}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds s)
    (regs : ReaderBlockEntry l ds0 v)
    (consumed : Musl.Stdio.ExitFile.consumed s.external fp) :
    DiagnosticEntry l 24 (Fn.read_checkpoint.b24 place_read_checkpoint) v s := by
  obtain ⟨_, _, _, heap, _, _, _, _, stdio, stdinRead, stdoutWrite, _, _, _⟩ := frame.files
  obtain ⟨_, win, _⟩ := frame.statics.window
  have tab : Llama2c.Main.Exit.ExitFileTable [⟨fp, .checkpoint⟩] s.external := by
    apply Llama2c.Main.Exit.ExitFileTable.ofStdio stdio (.inr ⟨_, rfl⟩) stdinRead stdoutWrite _ win.injective
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact consumed
  have own : (fp, allocationBytes) ∈ H.allocs :=
    (stdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have inv : HeapInv (heapEnv l) s.external H := frame.at_ ▸ heap.inv
  obtain ⟨r, hr, _, rlo, rhi⟩ := inv.1.allocsGroup (fp, allocationBytes) own
  have hfp_in_r : Within (fp, Musl.Stdio.fileBytes) r.range :=
    ⟨rlo, Nat.le_trans (Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _) rhi⟩
  have layout := frame.cut0.extra.locals.layout
  have win0 := frame.cut0.extra.locals.heap.window
  refine .b24 fp (diagnosticCommon frame regs) tab ?_
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (NumDisjoint.within hfp_in_r (by unfold Within; decide)
      (inv.1.regionsForeign r hr _ layout.dataSeg)).symm
  · exact (NumDisjoint.within hfp_in_r (by unfold Within; decide)
      (inv.1.regionsForeign r hr _ layout.dataSeg)).symm
  · obtain ⟨f, hf, flo, fhi⟩ := layout.stackForeign
    let top := (reg (atPrefix l ds0) .rsp + 24) + 968
    have hsp : readerSp l ds0 = top - BitVec.ofNat 64 992 := by dsimp only [top, readerSp]; bv_omega
    have hstk : (word v 4 - 8) - BitVec.ofNat 64 1024 = top - BitVec.ofNat 64 2112 := by
      rw [slotWord regs, hsp]; bv_omega
    have h2112 : (top - BitVec.ofNat 64 2112).toNat = top.toNat - 2112 :=
      win0.at_ (k := 2112) (by decide)
    have hbase0 : (top - BitVec.ofNat 64 32712).toNat = top.toNat - 32712 := win0.base
    have hlow0 : 32712 ≤ top.toNat := win0.low
    change f.1.toNat ≤ (top - BitVec.ofNat 64 32712).toNat at flo
    change (top - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ f.1.toNat + f.2 at fhi
    rw [hbase0] at flo fhi
    have hwithin : Within ((word v 4 - 8) - BitVec.ofNat 64 1024, 1032) f := by
      refine ⟨?_, ?_⟩
      · dsimp only; rw [hstk, h2112]
        exact Nat.le_trans flo (Nat.sub_le_sub_left (by decide : 2112 ≤ 32712) _)
      · dsimp only; rw [hstk, h2112]
        have hsub : top.toNat - 2112 + 1032 ≤ top.toNat - 32712 + (32712 + 56) := by
          generalize top.toNat = T at hlow0 ⊢; omega
        exact Nat.le_trans hsub fhi
    exact (NumDisjoint.within hfp_in_r hwithin (inv.1.regionsForeign r hr f hf)).symm

theorem b25Entry {l ds0 H0 ds s v}
    (frame : ReaderFrame l ds0 H0 .failedOpen ds s)
    (regs : ReaderBlockEntry l ds0 v)
    (df : v[22].get 1 = 0)
    (pathEq : word v 5 = reg (atPrefix l ds0) .rdi)
    (extra : ReaderExtra l ds0 s.external) :
    DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v s := by
  have hslot := slotWord regs
  have hnat := slotToNat frame.statics
  have win0 := frame.cut0.extra.locals.heap.window
  let top := (reg (atPrefix l ds0) .rsp + 24) + 968
  have hsp : readerSp l ds0 = top - BitVec.ofNat 64 992 := by dsimp only [top, readerSp]; bv_omega
  have hrAt : (readerSp l ds0).toNat = top.toNat - 992 := by
    rw [hsp]; exact win0.at_ (k := 992) (by decide)
  have hpa : top.toNat ≤ (reg (atPrefix l ds0) .rdi).toNat :=
    frame.cut0.extra.modelPath.2.2.2.2.1
  refine .b25 (diagnosticCommon frame regs)
    (diagnosticMessage frame regs df frame.files (by decide))
    ?_ frame.statics.rodata ?_ ?_ ?_
  · rw [hslot, hnat]; have := frame.statics.floor; have := frame.statics.align; omega
  · rw [hslot, hnat, pathEq]; have := frame.statics.floor; omega
  · rw [pathEq]; exact extra.pathRead
  · rw [pathEq]; exact extra.pathBytes

theorem b27Entry {l ds0 H0 ds s v}
    (frame : ReaderFrame l ds0 H0 .mapped ds s)
    (regs : ReaderBlockEntry l ds0 v)
    (df : v[22].get 1 = 0) :
    DiagnosticEntry l 27 (Fn.read_checkpoint.b27 place_read_checkpoint) v s := by
  obtain ⟨_, _, _, _, tab, _, _⟩ := frame.files
  exact .b27 (diagnosticCommon frame regs)
    (diagnosticMessage frame regs df tab (by decide))
    (frame.statics.rodata.access 0x41304a 13 (by decide) (by decide))

theorem b29Entry {l ds0 H0 ds s v}
    (frame : ReaderFrame l ds0 H0 .closed ds s)
    (regs : ReaderBlockEntry l ds0 v)
    (df : v[22].get 1 = 0) :
    DiagnosticEntry l 29 (Fn.read_checkpoint.b29 place_read_checkpoint) v s := by
  obtain ⟨_, _, _, _, tab, _⟩ := frame.files
  exact .b29 (diagnosticCommon frame regs)
    (diagnosticMessage frame regs df tab (by decide))
    (frame.statics.rodata.access 0x41303c 13 (by decide) (by decide))

end ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24
