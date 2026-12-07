import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Resources
import ProvableZdr.Llama2c.ReadCheckpoint.Plan

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
open Basic Llama2c.ReadCheckpoint ProvableZdr.Llama2c.RunState.Machine

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Spec Composition Composition.CallLegs Llama2c.Main.Exit
open ProvableZdr.Llama2c.RunState.Machine WriteRequest Composition.Concrete

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- The same fwrite activation supplies the callback frame, the physical
    buffer and errno scratch, and its permission to write to the sink. -/
structure LiteralAdmission (l : Launch) (c core writer : Call) : Prop where
  saved : PipeWrite.FwriteFrame c core writer
  source : ∃ sp, Source writer sp
  scratch : Scratch writer
  environment : PipeWrite.Environment writer 2 l.ports.sink
  window : Window writer.mem writer.rsp 992 8
  floor : 0x419000 ≤ writer.rsp.toNat-992
  file : WriteRequest.file writer = stderr
  errno : Musl.errnoSlot (prepared writer) (word writer.args 53) = 0x4180ac

theorem checkpointLiteralAdmission {l : Launch} {v s ptr pc c core writer}
    (common : DiagnosticCommon v s.external) (data : DiagnosticMessage l v s 13)
    (args : FwriteArgs ptr v s.external c.args) (mem : c.mem = memStore s.external (slot v) pc)
    (ret : c.ret = pc) (pcLow : pc.toNat < Memory.userLimit)
    (literal : Readable s.external ptr 13) (low : ptr.toNat+13 ≤ 0x416fc0)
    (site : LiteralWriterAt ptr 13 c core writer)
    (pipes : PipeFrame l s) (current : s.external.current = some l.tid) (kf : KernelFacts l s) :
    LiteralAdmission l c core writer := by
  have fp : Fwrite.fp c = stderr := args.2.2.2.1.trans data.stderrPtr.2
  have sp : c.rsp = slot v := args.2.2.2.2.1
  have push : KeptBytes s.external c.mem [(slot v,8)] := mem ▸ KeptBytes.store ..
  have edit := push.trans site.kept
  obtain ⟨above, original, top⟩ := common.window
  have wc : Window c.mem c.rsp 2208 8 := sp ▸ (original.shrink (Nat.le_refl _) top).of_space push.space
  have wSp : writer.rsp = c.rsp - 64 := site.inner.stack.trans site.outer.sp
  have ws : Window writer.mem writer.rsp 992 8 := wSp ▸
    (((wc.lower (d:=64) (by decide)).shrink (by decide) (by decide)).of_space site.kept.space)
  have shifted : writer.rsp.toNat = c.rsp.toNat - 64 := wSp ▸ wc.at_ (k:=64) (by decide)
  have floorC : 0x419000 ≤ c.rsp.toNat - 2208 := sp ▸ common.floor
  have bottom : 0x419000 ≤ writer.rsp.toNat-992 := by omega
  have topW : writer.rsp.toNat ≤ AddressSpace.userAddressLimit := by
    have upper : c.rsp.toNat ≤ AddressSpace.userAddressLimit := sp ▸ data.top
    omega
  have fs : word writer.args 53 = 0x418078 :=
    (congrArg Prod.fst site.inner.saved.2.2.2.2.2.2).trans ((congrArg Prod.fst site.outer.ctrl).trans
      ((congrArg (Value.get 64) (args.2.2.2.2.2.get 53 (by decide) (by decide))).trans common.fs))
  have self : memLoad writer.mem 0x418078 64 = 0x418078 := by
    have saved := site.loadOffFile wc (by decide) fp (a:=0x418078) (n:=64)
      (.inr (by decide)) (Nat.le_trans (by decide) floorC)
    rw [mem] at saved
    exact saved.trans ((loadAfterHighStore original.injective (by decide)
      (Nat.le_trans common.floor (Nat.sub_le _ _)) common.push.1).trans common.tls.2)
  have err : Musl.errnoSlot writer.mem (word writer.args 53) = 0x4180ac := by rw [Musl.errnoSlot,fs,self]; decide
  have tls : Tls writer.mem (word writer.args 53) writer.rsp 992 8 :=
    ⟨fs ▸ edit.readable common.tls.1, fs ▸ ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩,
     err ▸ edit.writable data.errnoWrite, err ▸ ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩⟩
  have lastErr : Musl.errnoSlot (prepared writer) (word writer.args 53) = 0x4180ac := by
    unfold Musl.errnoSlot
    rw [ws.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _) tls.fsOut]; exact err
  have sys := (heapSysOfKernel kf).of_kept edit
  obtain ⟨space, selected, _⟩ := sys.space
  have fileEq : WriteRequest.file writer = stderr := site.inner.file.trans (site.outer.file.trans fp)
  have vecSum : byteCount writer = 13 := by rw [←PipeWrite.entries_sum,site.vector]; rfl
  have sink := PipeWrite.Sink.ofFrame pipes current (.inr rfl) data.sinkBudget
  have after : PipeWrite.Sink writer.mem 2 l.ports.sink 13 := by
    obtain ⟨back, eq⟩ := edit.eq
    rw [eq]
    obtain ⟨⟨table,selected,d,number,opened⟩,queue,reader⟩ := sink
    exact ⟨⟨table,selected,{d with openFilePresent:=d.openFilePresent},number,opened⟩,queue,reader⟩
  have range : ptr.toNat+13 ≤ AddressSpace.userAddressLimit := Nat.le_trans low (by decide)
  refine ⟨site.savedFrame wc (by decide) ⟨by simpa [StackWords.slot] using site.entry.room.read 0, ret ▸ pcLow⟩
    (lastErr ▸ ⟨by decide,.inl (Nat.le_trans (by decide) floorC)⟩), ⟨space,?_⟩, directScratch ws (by decide) tls,
    ⟨vecSum ▸ after,vecSum ▸ (by decide),sys.ready.quiet,fun tid _ => sys.ready.noHandler tid _,sys.ready.kvm⟩,
    ws,bottom,fileEq,lastErr⟩
  exact site.source ws (by decide) topW ⟨Nat.le_trans low (by decide),.inl (Nat.le_trans low (Nat.le_trans (by decide : 0x416fc0≤0x419000) bottom))⟩
    (edit.readable literal) range (by decide) selected sys.allocated.mapped

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
