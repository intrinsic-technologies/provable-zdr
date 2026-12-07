import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenReplies
import ProvableZdr.Llama2c.Calls.FcloseStart
import ProvableZdr.Llama2c.Musl.Stdio.WriteIovecs

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls
open Vfprintf (coreSlot stream)

/-- Physical state when the formatter returns to the temporary stderr
    buffer. The descriptor and spill geometry refer to that same return. -/
structure OpenFlush (c : Call) (m : KernelData) : Prop where
  call : Vfprintf.FlushEntry c m
  window : Vfprintf.TemporaryWindow c m
  stderr : stream c=Musl.Stdio.stderr
  fd : field m (stream c) 120 32=2
  stack : Window m (coreSlot c) 112 8
  floor : 0x417020+232≤(coreSlot c).toNat-112

/-- The callback's saved register slots, stderr descriptor and buffer bound
    all come from the same physical temporary flush. -/
theorem OpenFlush.writerInput {c mid inner} (h : OpenFlush c mid.store)
    (flush : Vfprintf.FlushAt c mid inner) :
    WriteRequest.Input inner 2 ∧ (WriteRequest.buffered inner).toNat≤80 := by
  have fr : KeptBytes mid.store inner.mem [(coreSlot c,8)] := flush.memory ▸ KeptBytes.store _ _ _
  have win : Window inner.mem inner.rsp 112 8 := flush.sp ▸ h.stack.of_space fr.space
  have file : WriteRequest.file inner=stream c := flush.file
  have data := WriteRequest.fileAccessOfSpace h.call.file fr.space
  have far : Outside (coreSlot c) 112 8 (stream c) fileBytes := by
    rw [h.stderr]; exact ⟨by decide,.inl h.floor⟩
  have slot : Apart mid.store (coreSlot c) 8 (stream c) fileBytes := by
    simpa using (h.stack.outApart far (x:=(coreSlot c-BitVec.ofNat 64 0,8))
      ⟨0,by decide,by change 8≤0+8; decide,rfl⟩).symm
  have input : WriteRequest.Input inner 2 := by
    refine ⟨win.room inner rfl rfl (by decide) (by decide),file ▸ data,?_,?_,.inr rfl⟩
    · intro i; rw [file]; exact (win.apartSlot inner rfl (by decide) (by decide) (flush.sp ▸ far) i).symm
    · rw [file]; exact (flush.field h.call.file slot 120 32 (by decide) (by decide)).trans h.fd
  have amount : (WriteRequest.buffered inner).toNat≤80 := by
    have hi := h.window.bounds
    unfold WriteRequest.buffered WriteRequest.pos WriteRequest.base
    rw [file,flush.field h.call.file slot 40 64 (by decide) (by decide),flush.field h.call.file slot 56 64 (by decide) (by decide)]
    rcases hi with ⟨b,p,_⟩|⟨lo,b,p,upper⟩
    · rw [p,b]; decide
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr b)]; omega
  exact ⟨input,amount⟩

/-- From the emitting printf_core return, vfprintf calls __stdio_write
    and reaches writev(2) with exactly the live buffer and the zero-byte
    flush argument. Both empty and nonempty temporary buffers are covered. -/
theorem OpenFlush.writev {c core mid} (h : OpenFlush c mid.store)
    (child : Vfprintf.CoreChild c core (stream c)) (bp : word core.args 5=0) (abi : core.Returns mid)
    (s : List (Frame KernelData)) :
    ∃ inner w regs, Vfprintf.FlushAt c mid inner ∧
      StepsLe Img.image 37 (Vfprintf.block 8 Img.Fn.vfprintf.b8 mid.values mid.store s)
        (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w (WriteRequest.prepared inner) (Vfprintf.writeFrames s)) ∧
      (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w (WriteRequest.prepared inner) (Vfprintf.writeFrames s)).blockStep Img.image=
        .kernel regs (WriteRequest.prepared inner) (.block "__stdio_write" 11 12 (Vfprintf.writeFrames s)) ∧
      WriteRequest.Request inner 2 (WriteRequest.iovAddr inner) (WriteRequest.iovCount inner) (WriteRequest.buffered inner) regs ∧
      Musl.IovecsAt (WriteRequest.prepared inner) (WriteRequest.iovAddr inner) (WriteRequest.entries inner) ∧
      WriteRequest.bytes inner=0 ∧ WriteRequest.count inner=0 ∧ (WriteRequest.buffered inner).toNat≤80 := by
  obtain ⟨inner,flush,route⟩ := Vfprintf.flushRoute child bp abi h.call s
  obtain ⟨input,amount⟩ := h.writerInput flush
  obtain ⟨t,w,regs,enter,steps,sys,req⟩ := WriteRequest.request inner input (Vfprintf.writeFrames s)
  refine ⟨inner,w,regs,flush,(route t enter).trans steps,sys,?_,WriteRequest.asIovecs input,flush.source,flush.count,amount⟩
  have remain : WriteRequest.buffered inner+WriteRequest.count inner=WriteRequest.buffered inner := by
    rw [show WriteRequest.count inner=0 from flush.count]; bv_omega
  exact remain ▸ req

end ProvableZdr.Llama2c.BuildTokenizer.Build
