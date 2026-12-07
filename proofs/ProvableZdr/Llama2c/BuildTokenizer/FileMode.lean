import ProvableZdr.Llama2c.BuildTokenizer.FileCursor

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng

/-- The actual orientation call resets both input cursors to the end of the
    FILE buffer. The return-word push at the indirect callback keeps them there. -/
structure CallbackEntry (d : Call) (id : FileId) (pos : Nat) (pages : ReadFileVector.Pages)
    (bytes : List UInt8) (initial : KernelState) : Prop extends Llama2c.ReadCheckpoint.RefillKernel d.mem id pages bytes initial where
  offset : At d.mem id pos
  rep : FileRep d.mem (word d.args 7) .tokenizer
  empty : field d.mem (word d.args 7) 8 64=field d.mem (word d.args 7) 16 64
  low : (field d.mem (word d.args 7) 8 64).toNat≤Memory.userLimit

theorem callbackEntry {c n m oriented v d id pos pages bytes initial}
    (k : Llama2c.ReadCheckpoint.RefillKernel m id pages bytes initial) (rep : FileRep m (Fread.fp c) .tokenizer)
    (off : At m id pos) (room : Fread.ModeRoom c m) (mode : Fread.ModeResult c m oriented)
    (child : Fread.DataChild c n v oriented.store d) : CallbackEntry d id pos pages bytes initial := by
  have link : KeptBytes oriented.store d.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have after := k.kept mode.frame (by
    intro x hx; simp only [Fread.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact room.linkWrite
    · exact room.saveWrite
    · exact rep.writable)
  have next := after.kept link (by intro x hx; obtain rfl := List.mem_singleton.mp hx; exact mode.frame.writable room.linkWrite)
  obtain ⟨file,_,first,last⟩ := mode.stream room rep
  have access := WriteRequest.fileAccessOfSpace room.file mode.frame.space
  have same (o b : Nat) (nz : 0<b/8) (hi : o+b/8≤232) :
      field d.mem (Fread.fp c) o b=field oriented.store (Fread.fp c) o b := by
    apply link.load (access.readAt o _ hi nz).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact (access.apartFrame (Apart.of_space' mode.frame.space room.linkFile) o _ hi nz).symm
  rw [←child.file] at file first last same
  have file' := file.ofFieldsWithFlags link.space (by rw [same 0 32 (by decide) (by decide)]; exact file.flags)
    (fun o b h => same o b h.2.1 h.2.2)
  have bound := file.bufLow
  change (FileKind.tokenizer.buffer (word d.args 7)).toNat+1024≤Memory.userLimit at bound
  have endAddr : (FileKind.tokenizer.buffer (word d.args 7)+BitVec.ofNat 64 FileKind.tokenizer.capacity).toNat=
      (FileKind.tokenizer.buffer (word d.args 7)).toNat+1024 := by
    change (_+BitVec.ofNat 64 1024).toNat=_
    rw [BitVec.toNat_add_of_lt (by change _+1024<2^64; change _≤0x800000000000 at bound; omega)]; rfl
  exact ⟨next,(off.kept mode.frame).kept link,file',
    by rw [same 8 64 (by decide) (by decide),same 16 64 (by decide) (by decide),first,last],
    by rw [same 8 64 (by decide) (by decide),first,endAddr]; exact bound⟩

end ProvableZdr.Llama2c.BuildTokenizer.File
