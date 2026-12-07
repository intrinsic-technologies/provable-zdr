import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Heap
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Stack

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

open Llama2c.Main Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio

theorem locals {l ds0 H0 ds s H} (f : ReaderFrame l ds0 H0 .mapped ds s)
    (inv : HeapInv (heapEnv l) s.external H) (warm : H.ctx.initDone ≠ 0)
    (reads : CallLegs.ExitReads s.external) (stdio : Concrete.StdioInv l s H)
    (table : Exit.ExitFileTable [] s.external) (sent : ReaderSentinels l ds0 s.external)
    (source : Llama2c.pipeBytes s l.ports.source = Llama2c.pipeBytes (atPrefix l ds0) l.ports.source)
    (fsdf : word (argsOf (LinuxUser.Machine.ThreadContext.capture s)) 53 = 0x418078 ∧ (argsOf (LinuxUser.Machine.ThreadContext.capture s))[22].get 1 = 0) :
    MainLocalsMem l H s (readerSp l ds0 + 24) := by
  let B := readerSp l ds0 + 24
  have old := f.cut0.extra.locals
  have heap := heapHere f inv warm reads
  have win := heap.window
  obtain ⟨ptr,arg,_⟩ := checkpointModeArgument f inv
  change memLoad _ (B+8) 64 = _ at ptr
  have lit (t : Mode.Test) : CString s.external t.literal t.bytes := by
    have lo : 0x413000 ≤ t.literal.toNat := by cases t <;> decide
    have hi : t.literal.toNat + (t.bytes.length+1) ≤ 0x415de8 := by cases t <;> decide +kernel
    have before := old.mode.literal t
    refine ⟨before.1,f.statics.rodata.access _ _ lo hi,fun i h => ?_⟩
    have fit : i < t.bytes.length+1 := by simpa using h
    have n := toNat_add_ofNat (Nat.le_trans hi (by decide : 0x415de8 ≤ Memory.userLimit)) fit
    have lo' : 0x413000 ≤ (t.literal+BitVec.ofNat 64 i).toNat := by omega
    have hi' : (t.literal+BitVec.ofNat 64 i).toNat < 0x415de8 := by omega
    apply Eq.trans _ (before.2.2 i h)
    simpa [memLoad] using congrArg UInt8.toBitVec ((f.statics.rodata.byte _ lo' hi').trans
      (f.cut0.extra.rodata.byte _ lo' hi').symm)
  have mode : Mode.Inputs s.external B (memLoad s.external (B+8) 64) := by
    refine ⟨win.injective,old.mode.low,?_,?_,?_,rfl,arg,lit,?_,old.mode.litApart⟩
    · rw [show B = B+968-968 by bv_omega]
      exact win.readAt (k:=968) (by decide) (by decide)
    · rw [show B-8 = B+968-976 by bv_omega]
      exact win.readAt (k:=976) (by decide) (by decide)
    · rw [show B-8 = B+968-976 by bv_omega]
      exact win.writeAt (k:=976) (by decide) (by decide)
    · rw [ptr]; exact old.mode.argApart
  have empty := (table.windows stdin (.inl rfl)).2.2
  change MainLocalsMem l H s B
  refine ⟨mode,?_,?_,?_,fsdf.1,fsdf.2,old.abi,old.top,heap,old.layout,stdio.noFiles,
    ⟨sent.first,sent.second⟩,⟨empty,stdio.staticErr.stderrLbf rfl⟩,
    ⟨source.trans old.pristine.source,empty,?_⟩⟩
  · change _ ≤ (memLoad _ (B+8) 64).toNat
    rw [ptr]; exact old.argvHigh
  · have addr : B+24 = readerSp l ds0 + BitVec.ofNat 64 48 := by dsimp only [B]; bv_omega
    change memLoad _ (B+24) 64 = _
    rw [addr,(preservedLoad f 48 (by decide) (by decide)).2.2.2,←addr]
    exact old.user
  · have addr : B+32 = readerSp l ds0 + BitVec.ofNat 64 56 := by dsimp only [B]; bv_omega
    change memLoad _ (B+32) 64 = _
    rw [addr,(preservedLoad f 56 (by decide) (by decide)).2.2.2,←addr]
    exact old.system
  · rw [f.statics.noOutput.sink,f.statics.noOutput.stdout,f.statics.noOutput.stderr]; rfl

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
