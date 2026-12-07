import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterLanding
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatFlush
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnostic

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open Musl.Stdio.WriteRequest Composition
set_option maxRecDepth 12000

abbrev checkpointEmitStack := Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc ::
  Musl.Stdio.Print.frames true (frames 26 0x402122 [])

/-- The caller, the dry call, and the emitting core on the b25 control path. -/
structure CheckpointOutputStart (v : Regs) (m : KernelData) where
  caller : Call
  vf : Call
  dry : Call
  checked : Vfprintf.Out
  core : Call
  above : Nat
  callerWindow : Window caller.mem caller.rsp 2208 8
  callerArgs : FprintfArgs v m caller.args
  callerMem : caller.mem=memStore m (slot v) (0x402122 : Ptr)
  pc : caller.ret=0x402122
  entry : Musl.Stdio.Print.Entry caller
  arrived : Musl.Stdio.Print.Arrived caller true vf
  file : Vfprintf.stream vf=stderr
  window : Window vf.mem vf.rsp 1984 (above+224)
  floor : 0x419000≤vf.rsp.toNat-1984
  inspected : Vfprintf.CoreChild vf dry 0
  dryMem : dry.mem=Vfprintf.dryMem vf
  parsed : Musl.Fmt.Print.DryResult dry (Musl.Fmt.Print.coreBase dry) checked
  rep : FileRep checked.store (Vfprintf.stream vf) .stderr
  room : Vfprintf.FreshRoom .temporary vf checked.store
  child : Vfprintf.CoreChild vf core (Vfprintf.stream vf)
  lock : word core.args 5=0
  mem : core.mem=Vfprintf.freshMem .temporary vf checked.store
  memory : CheckpointEmitMemory core (vf.rsp-808) (Musl.Stdio.Print.saveArea caller) (word v 5)
  ret : core.Returnable
  path : Span 1353 (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v m [])
    ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 core.args core.mem).withStack checkpointEmitStack)

theorem CheckpointOutputStart.flushEntry {v m} (h : CheckpointOutputStart v m) :
    CheckpointFlush h.vf h.core.mem := by
  let B := h.vf.rsp-808
  have sp : h.vf.rsp=B+808#64 := by dsimp [B]; bv_omega
  have dry := (checkpointDryFrame h.window h.inspected h.dryMem h.parsed).1
  have c := h.window.of_space dry.space
  obtain ⟨_,fresh⟩ := Vfprintf.freshFrame .temporary h.vf h.checked.store
  have view := (congrArg Memory.space h.mem).trans fresh.space
  have w := c.of_space view
  have cs : Vfprintf.coreSlot h.vf=h.vf.rsp-416 := by unfold Vfprintf.coreSlot Vfprintf.base; bv_omega
  have old : Vfprintf.oldBuffer h.vf=B+424#64 := by unfold Vfprintf.oldBuffer Vfprintf.base; rw [sp]; bv_omega
  have buf : Vfprintf.scratchBuffer h.vf=B+512#64 := by unfold Vfprintf.scratchBuffer Vfprintf.base; rw [sp]; bv_omega
  have region : Region h.checked.store B 808 := ⟨c.readAt (k:=808) (by decide) (by omega),
    c.writeAt (k:=808) (by decide) (by decide),fun a b _ _ => c.injective a b trivial trivial⟩
  have file := h.room.file
  have sep : Sep h.checked.store B 808 (Vfprintf.stream h.vf) 232 := ⟨region,
    ⟨file.read,file.write,file.injective⟩,h.file ▸ c.injective.apart region.low (by decide)
      (.inr (by change 0x417108≤B.toNat; have := h.memory.file.above; exact this))⟩
  obtain ⟨b,p,e,buffer,size,rpos,rend,_,saved⟩ := checkpointFreshFile sep sp
  rw [←h.mem] at b p e buffer size rpos rend saved
  have render := checkpointRenderFrame c h.floor h.file h.rep h.room h.child h.mem
  have below := w.low
  have bn : (B+512#64).toNat=B.toNat+512 := toNat_add_ofNat region.low (by decide : 512<808)
  have en : (80#64+(B+512#64)).toNat=B.toNat+592 := by
    rw [show 80#64+(B+512#64)=B+592#64 by bv_omega]; exact toNat_add_ofNat region.low (by decide : 592<808)
  have slot : (Vfprintf.coreSlot h.vf).toNat=h.vf.rsp.toNat-416 := cs ▸ w.at_ (k:=416) (by decide)
  have oo : Vfprintf.oldBuffer h.vf=h.vf.rsp-384 := by unfold Vfprintf.oldBuffer Vfprintf.base; bv_omega
  refine ⟨⟨WriteRequest.fileAccessOfSpace file view,oo ▸ w.readAt (k:=384) (by decide) (by omega),?_,
    render.2.2.1,cs ▸ w.writeAt (k:=416) (by decide) (by decide)⟩,
    ⟨buffer.trans buf.symm,size,?_,rpos,rend⟩,h.file,render.2.2.2.1,
    cs ▸ ((w.lower (d:=416) (by decide)).shrink (by decide) (by omega)),?_⟩
  · rw [old,saved,h.rep.buf]; change (0x4177d0 : Ptr)≠0; decide
  · rw [buf,b,p,e]
    exact .inr ⟨Nat.le_refl _,Nat.le_refl _,by omega,by omega⟩
  · have := h.floor; omega

abbrev checkpointWriteStack := Vfprintf.writeFrames (Musl.Stdio.Print.frames true (frames 26 0x402122 []))

structure CheckpointWritePacket {v m} (h : CheckpointOutputStart v m) where
  mid : Vfprintf.Out
  writer : Call
  beforeCall : Regs
  args : Regs
  fin : ErrFinal (requireQuiet:=false) (h.vf.rsp-808) 22 h.core mid.store
  bytes : chunk mid.store (errBuffer (h.vf.rsp-808)) 22=Formats.ascii "Couldn't open file /m\n"
  room : CheckpointFlush h.vf mid.store
  flush : Vfprintf.FlushAt h.vf mid writer
  input : Input writer 2
  path : Span 16958 (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v m [])
    (WriteRequest.block 11 Fn.__stdio_write.b11 beforeCall (prepared writer) checkpointWriteStack)
  syscall : (WriteRequest.block 11 Fn.__stdio_write.b11 beforeCall (prepared writer) checkpointWriteStack).blockStep image =
    .kernel args (prepared writer) (.block "__stdio_write" 11 12 checkpointWriteStack)
  req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer+count writer) args

theorem CheckpointWritePacket.vector {v m h} (p : @CheckpointWritePacket v m h) :
    base p.writer=Vfprintf.scratchBuffer h.vf ∧ buffered p.writer=22 ∧
    entries p.writer=diagnosticBuffers (Vfprintf.scratchBuffer h.vf) 22 true := by
  let B := h.vf.rsp-808
  have file := p.room.stderr
  have far : Outside (Vfprintf.coreSlot h.vf) 112 8 (Vfprintf.stream h.vf) Musl.Stdio.fileBytes :=
    file ▸ ⟨by decide,.inl p.room.floor⟩
  have apart : Apart p.mid.store (Vfprintf.coreSlot h.vf) 8 (Vfprintf.stream h.vf) Musl.Stdio.fileBytes := by
    simpa using (p.room.stack.outApart far (x:=(Vfprintf.coreSlot h.vf-BitVec.ofNat 64 0,8))
      ⟨0,by decide,by change 8≤0+8; decide,rfl⟩).symm
  have buf : Vfprintf.scratchBuffer h.vf=errBuffer B := by unfold Vfprintf.scratchBuffer Vfprintf.base errBuffer B; bv_omega
  have writerFile : WriteRequest.file p.writer=Vfprintf.stream h.vf := p.flush.file
  have base_ : base p.writer=errBuffer B := by
    unfold base; rw [writerFile,p.flush.field p.room.call.file apart 56 64 (by decide) (by decide),file,p.fin.file.wbase]
  have pos_ : pos p.writer=errBuffer B+22#64 := by
    unfold pos; rw [writerFile,p.flush.field p.room.call.file apart 40 64 (by decide) (by decide),file,p.fin.file.wpos]
  have ne : pos p.writer≠base p.writer := by rw [base_,pos_]; bv_omega
  have size : buffered p.writer=22 := by unfold WriteRequest.buffered; rw [base_,pos_]; bv_omega
  refine ⟨base_.trans buf.symm,size,?_⟩
  rw [WriteRequest.entries,ite_eq_right ne]
  simp only [bufferVec,callerVec,show WriteRequest.bytes p.writer=0 from p.flush.source,show count p.writer=0 from p.flush.count,size,base_,buf,diagnosticBuffers]
  rfl

end ProvableZdr.Llama2c.ReadCheckpoint
