import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageWritev
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnostic

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio WriteRequest Img Llama2c.Calls

/-- The temporary buffer is the first iovec. The flush supplies a null,
    zero-length second iovec. The request length and the bytes are taken
    from the actual pending writer state. -/
theorem openMessagePacket {vf mid inner t s} (room : Build.OpenFlush vf mid.store)
    (flush : Vfprintf.FlushAt vf mid inner)
    (packet : Build.OpenWritevFor inner t s (Formats.ascii "couldn't load /t\n")) :
    Input inner 2 ∧ inner.ret.toNat<Memory.userLimit ∧
    entries inner=Llama2c.ReadCheckpoint.diagnosticBuffers (base inner) 17 true ∧
    ∃ regs w, t=block 11 Fn.__stdio_write.b11 w (prepared inner) (Vfprintf.writeFrames s) ∧
      t.blockStep image=.kernel regs (prepared inner) (.block "__stdio_write" 11 12 (Vfprintf.writeFrames s)) ∧
      Request inner 2 (iovAddr inner) (iovCount inner) (buffered inner+count inner) regs ∧
      (entries inner).flatMap (chunk (prepared inner))=Formats.ascii "couldn't load /t\n" := by
  obtain ⟨regs,w,thread,atSys,req,_,src,n,countBytes,payload⟩ := packet
  have size : (buffered inner).toNat=17 := countBytes.trans (by decide +kernel)
  have nonempty : pos inner≠base inner := by
    intro same
    simp [buffered,same] at size
  have pc : inner.ret=Vfprintf.writePC := by
    unfold Call.ret
    rw [flush.sp,flush.memory]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ room.call.push
  refine ⟨(room.writerInput flush).1,pc ▸ (by decide),?_,regs,w,thread,atSys,?_,payload⟩
  · simp only [WriteRequest.entries,ite_eq_right nonempty,bufferVec,callerVec,size,src,n,Llama2c.ReadCheckpoint.diagnosticBuffers]
    rfl
  · have total : buffered inner+count inner=buffered inner := by rw [n]; bv_omega
    rw [total]; exact req

end ProvableZdr.Llama2c.BuildTokenizer.Machine
