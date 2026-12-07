import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadAreas
import ProvableZdr.Llama2c.ChatLoop.Prompt.Room

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

/-- The FILE record and backing input buffer are outside the chat stack. -/
structure InputApart (m : KernelData) (sp : Musl.Stdio.Ptr) : Prop where
  file : Apart m stdin 232 (Prompt.base sp) 3648
  buffer : Apart m ReadLine.buffer 1024 (Prompt.base sp) 3648

/-- The first user destination starts at RSP+656. The repeated user path
    reloads this same pointer. Both keep the caller's earlier local bytes,
    including the saved pointer and the system string at RSP+144. -/
theorem localAreas {s v m r} (args : ReadArgs s v m r) (room : Prompt.Room m (word v 4))
    (inputs : InputApart m (word v 4)) (dest : Fgets.dest r=word v 4+656)
    (off len : Nat) (size : 0<len) (fits : off+len≤656) :
    ReadAreas r (word v 4+BitVec.ofNat 64 off) len := by
  let sp := word v 4
  have view : Memory.space r.mem=Memory.space m := args.mem ▸ (readFrame s v m).space
  have stack : r.rsp-176=Prompt.base sp+BitVec.ofNat 64 1144 := by rw [args.rsp]; unfold Prompt.base sp; bv_omega
  have part := room.sub 1144 184 (by decide) (by decide)
  have stk := room.apartAt (1328+off) len 1144 184 (by omega) (by decide) size (by decide) (by omega)
  have dst := room.apartAt (1328+off) len (1328+656) 512 (by omega) (by decide) size (by decide) (by omega)
  have file := (room.apartOut inputs.file (1328+off) len (by omega) size).symm
  have buf := (room.apartOut inputs.buffer (1328+off) len (by omega) size).symm
  rw [Prompt.offset (word v 4) off,←stack] at stk
  rw [Prompt.offset (word v 4) off,Prompt.offset (word v 4) 656] at dst
  rw [Prompt.offset (word v 4) off] at file buf
  refine ⟨?_,Apart.of_space' view stk,Apart.of_space' view file,Apart.of_space' view buf,?_⟩
  · rw [stack]; exact part.ofSpace view
  · rw [dest]; exact Apart.of_space' view dst

end ProvableZdr.Llama2c.ChatLoop.Guide
