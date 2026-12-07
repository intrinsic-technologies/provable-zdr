import ProvableZdr.Llama2c.ReadCheckpoint.RefillState
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderPrefix

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

theorem RegularRefillState.buffered {c above kind initial inode pages bytes k}
    (here : RegularRefillState c above kind initial inode pages bytes c.mem)
    (h : RegularFileRoom c above kind) (en : Fread.Entry c) (copy : Fread.Buffered c k)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) :
    RegularRefillState c above kind initial inode pages bytes k := by
  have retained := h.retained below dataDest statics
  have after := copy.anyStream en retained here.file (.inr (.inr (.inr ⟨_,List.mem_cons_self,rfl⟩)))
  exact here.kept copy.frame after (h.prefixWrites here.tls tpDest here.tpFile)

theorem RefillState.buffered {c above initial inode pages body k}
    {allowExpiry : Bool} (here : RefillState c above initial inode pages body c.mem allowExpiry)
    (h : HeaderRoom c above) (en : Fread.Entry c) (copy : Fread.Buffered c k)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) :
    RefillState c above initial inode pages body k allowExpiry := by
  have retained := h.retained below statics
  have after := copy.anyStream en retained here.file (.inr (.inr (.inr ⟨_,List.mem_cons_self,rfl⟩)))
  exact here.kept copy.frame after (h.prefixWrites here.tls here.tpFile)

theorem AtOffset.sourceFields {a : ReadFile.Activation} {id pos bytes pages}
    (at_ : AtOffset a.caller.mem id pos) (image : FileImage a.caller.mem id pages bytes) (fd : a.fd=3) :
    a.source.file.file.file=id ∧ a.source.file.file.openFile.offset=pos ∧ a.size=bytes.length ∧ a.pages=pages :=
  FileOffset.sourceFields at_ image (fd ▸ rfl)

end ProvableZdr.Llama2c.ReadCheckpoint
