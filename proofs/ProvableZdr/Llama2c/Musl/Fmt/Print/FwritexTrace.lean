import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteTrace

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- Only __fwritex calls occur in this trace. Each record certifies the
actual source memory, FILE pointer, byte count, contract and syscall log. -/
inductive FwritexTrace (writer : CallsSpec true) (f : BitVec 64) : List Bytes → Transcript → Prop
  | nil : FwritexTrace writer f [] []
  | cons {ctx : writer.Ctx} {d : Call} {bs o log chunks rest}
      (args : WriteAction.direct.bytes f bs d) (pre : writer.pre ctx d.args d.mem)
      (post : writer.post ctx o log) (tail_ : FwritexTrace writer f chunks rest) :
      FwritexTrace writer f (bs::chunks) (log++rest)

private theorem padByte {c B d} (hit : PadWriterChild c B d) :
    chunk d.mem (word d.args 7) ([48] : Bytes).length=[48] := by
  rw [hit.ptr]
  apply chunk_eq
  intro i hi
  change i<1 at hi
  obtain rfl : i=0 := by omega
  simpa [u64] using hit.byte

theorem WriterTrace.fwritex {s writer f chunks log} (trace : WriterTrace s writer f chunks log) :
    FwritexTrace writer f chunks log := by
  induction trace with
  | nil => exact .nil
  | @cons kind ctx d bs o rs xs rest args pre post _ ih =>
    cases kind with
    | direct => exact .cons args pre post ih
    | padZero =>
      obtain ⟨stream,_,_,_,rfl⟩ := args
      obtain ⟨holds,_,_,ready⟩ := pre
      obtain ⟨_,child,mid,hit,written,_⟩ := post
      have fptr := (congrArg (fun v : Regs => word v 7) holds.1).symm.trans stream
      exact .cons (ctx:=ctx.write child) (d:=child) ⟨hit.file.trans fptr,hit.len,padByte hit⟩
        (ready child hit).2.1 written ih

end ProvableZdr.Llama2c.Musl.Fmt.Print
