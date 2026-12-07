import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Prefix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.ReadCheckpoint.Plan
import ProvableZdr.Llama2c.RunState.Machine.MessageSpan

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
open Basic Llama2c.ReadCheckpoint ProvableZdr.Llama2c.RunState.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Spec Composition Composition.CallLegs Llama2c.Main.Exit Llama2c.Main.Exit.Trace ProvableZdr.Llama2c.RunState.Machine

/-- The two literal diagnostics use different ELF strings and caller frames. -/
inductive CheckpointLiteral : Nat → Body KernelData → Ptr → Ptr → Prop where
  | mmap : CheckpointLiteral 27 (Fn.read_checkpoint.b27 place_read_checkpoint) 0x41304a 0x402147
  | reopen : CheckpointLiteral 29 (Fn.read_checkpoint.b29 place_read_checkpoint) 0x41303c 0x40216c

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem CheckpointLiteral.enterSpan {b body msg pc} (site : CheckpointLiteral b body msg pc)
    {c core writer : Call} {t y}
    (entered : Thread.enterFn image "fwrite" c.args c.mem (frames (b+1) pc []) = some t)
    (pieces : MessageSteps t core writer y (frames (b+1) pc [])) :
    Span 107 t (WriteRequest.block 11 Fn.__stdio_write.b11 y (WriteRequest.prepared writer)
      (Fwrite.frames (frames (b+1) pc []))) := by
  obtain ⟨u,v,x,writeThread,start,one,two,test,jump,inside,three⟩ := pieces
  obtain ⟨F,found,orig,src⟩ := originOfFunction entered
  cases Option.some.inj (Fwrite.lookup.symm.trans found)
  obtain ⟨F,found,fromCore,corePt⟩ := originOfFunction start
  cases Option.some.inj (Fwritex.lookup.symm.trans found)
  have first := spanOfChecked (certifiedSites FwriteSites.sites) one orig (by
    rw [src,corePt]; cases site <;> decide +kernel)
  have setup := spanOfChecked (certifiedSites MessageCorridors.setupSites) two fromCore (by
    rw [corePt]; change unchecked _ (.atBlock "__fwritex" 1 [some ("fwrite",3), some ("read_checkpoint",b+1)]) _ _ _ = false; cases site <;> decide +kernel)
  have branch := (FwritexSites.block1.checked Fwritex.lookup (by rfl)).edge Fwritex.lookup (by decide) test
  have tail := (FwritexSites.block10.checked Fwritex.lookup (by rfl)).edge Fwritex.lookup (by decide) jump
  obtain ⟨F,found,fromWriter,writerPt⟩ := originOfFunction inside
  cases Option.some.inj (WriteRequest.lookup.symm.trans found)
  have last := spanOfChecked (certifiedSites WriterEntrySites.sites) three fromWriter (by
    rw [writerPt]; change unchecked _ (.atBlock "__stdio_write" 11 [some ("fwrite",3), some ("read_checkpoint",b+1)]) _ _ _ = false; cases site <;> decide +kernel)
  exact ((((first.trans setup).trans branch).trans tail).trans last).mono (by decide +kernel)

/-- Enter the real fwrite and follow it to the thirteen-byte writev request,
    retaining the exact frame that returns to b28 or b30. -/
theorem checkpointLiteralWritev {l : Launch} {b body msg pc} (site : CheckpointLiteral b body msg pc)
    {v : Regs} {s : KernelState} (common : DiagnosticCommon v s.external)
    (data : DiagnosticMessage l v s 13) :
    ∃ (c core writer : Call), ∃ t y regs, FwriteArgs msg v s.external c.args ∧ c.mem = memStore s.external (slot v) pc ∧
      c.ret = pc ∧ Thread.enterFn image "fwrite" c.args c.mem (frames (b+1) pc []) = some t ∧
      LiteralWriterAt msg 13 c core writer ∧
      Span 112 (ReadCheckpoint.block b body v s.external [])
        (WriteRequest.block 11 Fn.__stdio_write.b11 y (WriteRequest.prepared writer) (Fwrite.frames (frames (b+1) pc []))) ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 y (WriteRequest.prepared writer) (Fwrite.frames (frames (b+1) pc []))).blockStep image =
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames (frames (b+1) pc []))) ∧
      WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
        (WriteRequest.buffered writer+WriteRequest.count writer) regs := by
  obtain ⟨w, step, args⟩ : ∃ w, (ReadCheckpoint.block b body v s.external []).blockStep image =
      .ofOption (Thread.enterFn image "fwrite" w (memStore s.external (slot v) pc) (frames (b+1) pc [])) ∧
      FwriteArgs msg v s.external w := by
    cases site
    · exact fwrite27Call _ _ _ data.stderrPtr.1 common.push
    · exact fwrite29Call _ _ _ data.stderrPtr.1 common.push
  let c : Call := ⟨w, memStore s.external (slot v) pc⟩
  have sp : c.rsp = slot v := args.2.2.2.2.1
  have push := KeptBytes.store s.external (slot v) pc
  obtain ⟨above, win, top⟩ := common.window
  have win' : Window c.mem c.rsp 2208 above := sp ▸ win.of_space push.space
  have past : 0x419000 ≤ (slot v).toNat := Nat.le_trans common.floor (Nat.sub_le _ _)
  have hi : (slot v).toNat+8 ≤ Memory.userLimit := common.push.1
  have table := exitFileTableAfterHighStore data.table win.injective past hi (val := pc) (by simp)
  have fp : Fwrite.fp c = stderr := args.2.2.2.1.trans data.stderrPtr.2
  have len : Fwrite.total c = 13 := by change word w 6 * word w 2 = 13; rw [args.2.1,args.2.2.1]; decide
  have ret : c.ret = pc := by
    change memLoad (memStore s.external (slot v) pc) c.rsp 64 = pc
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ common.push
  obtain ⟨t, core, writer, y, regs, enter, atWriter, pieces, sys, req⟩ :=
    literalPrefixPieces win' top (by decide : 0 < (13 : Ptr).toNat) (sp ▸ common.floor) table.stderr
      fp args.1 len (frames (b+1) pc [])
  change Thread.enterFn image "fwrite" w (memStore s.external (slot v) pc) _ = some t at enter
  rw [enter] at step
  have edge : Span 5 (ReadCheckpoint.block b body v s.external []) t := by
    cases site
    · exact (siteB27.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step
    · exact (siteB29.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step
  exact ⟨c, core, writer, t, y, regs, args, rfl, ret, enter, atWriter,
    edge.trans (site.enterSpan (c:=c) enter pieces), sys, req⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
