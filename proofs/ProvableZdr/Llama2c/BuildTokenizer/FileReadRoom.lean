import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv
import ProvableZdr.Llama2c.ReadCheckpoint.DestinationPrefix
import ProvableZdr.Llama2c.ReadCheckpoint.RefillHistory
import ProvableZdr.Llama2c.ReadCheckpoint.RefillErrno
import ProvableZdr.Llama2c.BuildTokenizer.FilePrefix
import ProvableZdr.Llama2c.BuildTokenizer.FileHistory

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint

theorem frozenOffsetBound : Spec.Llama2c.tokBytes.toList.length+1051≤LinuxUser.Syscalls.Files.maxFileOffset := by
  have len (bs : Prelude.Bytes.Chunked) : bs.toList.length=bs.size := by
    simp [Prelude.Bytes.Chunked.toList,Prelude.Bytes.Chunked.toListFrom]
  rw [len,show Spec.Llama2c.tokBytes.size=Spec.Llama2c.tokLen by decide +kernel]
  decide

/-- The entry data that relates a public one-item fread reply to the exact
    bytes and logical offset of the tokenizer inode. -/
structure Item (c : Call) (id : FileId) (pos left : Nat) (pages : ReadFileVector.Pages)
    (bytes : List UInt8) (initial : KernelState) : Prop where
  ready : Fread.RegularReady c
  streams : Fread.Persistent c [⟨Fread.fp c,.tokenizer⟩]
  room : ReadRoom c left
  source : RefillKernel c.mem id pages bytes initial
  file : FileRep c.mem (Fread.fp c) .tokenizer
  cursor : Cursor c.mem (Fread.fp c) id bytes pos left

/-- Each callback writes after the already delivered prefix. Its remaining
    writes stay in the stream, libc's stack slots and the checked errno slot. -/
private theorem roomWithErrno {c above initial id pages bytes pos left}
    (h : RegularFileRoom c above .tokenizer)
    (current : RegularRefillState c above .tokenizer initial id pages bytes c.mem)
    (cur : Cursor c.mem (Fread.fp c) id bytes pos left)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (apart : ∀ {n m log o v d}, Fread.History c n m log → Fread.ModeResult c m o →
      Fread.Loop c v n → Fread.DataChild c n v o.store d →
      Tls d.mem (word d.args 53) c.rsp 2208 above →
      NumDisjoint (Fread.dst c,(Fread.size c).toNat) (Musl.errnoSlot d.mem (word d.args 53),4)) :
    ReadRoom c left := by
  have hist := fun {n m log} (past : Fread.History c n m log) =>
    current.history h whole en below dataDest tpDest statics past
  have refill {n m log o v} (past : Fread.History c n m log) (orient : Fread.ModeResult c m o)
      (loop : Fread.Loop c v n) {a : ReadFile.Activation} (child : Fread.DataChild c n v o.store a.caller)
      (r : ReadFile.Ready a) :
      n.toNat<(Fread.size c).toNat ∧ a.buf=regularBuf c ∧
      RegularRefillState c above .tokenizer initial id pages bytes a.caller.mem := by
    obtain ⟨bound,here⟩ := hist past
    have live := here.oriented h orient child
    have more : n.toNat<(Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply r.input.positive
      rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
    have buf := r.input.buffer
    rw [child.file,live.file.buf] at buf
    exact ⟨more,buf.symm,live⟩
  refine ⟨⟨h.destWrite.1,?_,?_⟩,h.retained below dataDest statics,cur.apartPrefix h,
    fun w hw => (h.prefixWrites current.tls tpDest current.tpFile w hw).1,?_⟩
  · intro n m log past w hw
    obtain ⟨bound,here⟩ := hist past
    exact h.modePrefix here.view bound w hw
  · intro n m log past o mode v loop a child ready w hw
    obtain ⟨lt,buf,live⟩ := refill past mode loop child ready
    have fs := callbackFS loop child
    have tls : Tls a.caller.mem (word a.caller.args 53) c.rsp 2208 above := fs ▸ live.tls
    have gap := apart past mode loop child tls
    exact h.callbackPrefix child live.view lt tls gap w (buf ▸ hw)
  · intro n m prior a o log past step
    obtain ⟨u,mode,v,loop,child⟩ := step.oriented
    obtain ⟨lt,buf,live⟩ := refill past mode loop child step.ready
    have fs := callbackFS loop child
    have access := h.callbackAccess child live.view lt whole (fs ▸ live.tls) (fs ▸ tpDest) (fs ▸ live.tpFile)
      (fs ▸ live.tpErrno) (fs ▸ live.errnoFile)
    refine ⟨fun w hw => (access.1 w (buf ▸ hw)).1,buf ▸ access.2,?_⟩
    have last := (callbackPositions child h.destWrite.1 lt).2.2.2
    have b : (regularBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
    have file := h.destGaps.2
    have bound := h.destWrite.1
    have lim := h.allocated.1
    change (Fread.fp c).toNat+1264≤Memory.userLimit at lim
    rw [buf]
    apply (h.window.of_space live.view).injective.apart (by omega) (by omega)
    change (regularBuf c).toNat+1024≤(ReadReply.lastByte a.caller).toNat ∨ (ReadReply.lastByte a.caller).toNat+1≤(regularBuf c).toNat
    omega

theorem stackReadRoom {c above initial id pages bytes pos left}
    (h : RegularFileRoom c above .tokenizer)
    (current : RegularRefillState c above .tokenizer initial id pages bytes c.mem)
    (cur : Cursor c.mem (Fread.fp c) id bytes pos left)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (lower : c.rsp.toNat+8≤(Fread.dst c).toNat)
    (upper : (Fread.dst c).toNat+(Fread.size c).toNat≤c.rsp.toNat+above) : ReadRoom c left := by
  apply roomWithErrno h current cur whole en below dataDest tpDest statics
  intro n m log o v d past mode loop child tls
  have err := tls.errnoOut.2
  change (Fread.dst c).toNat+(Fread.size c).toNat≤(Musl.errnoSlot d.mem (word d.args 53)).toNat ∨
    (Musl.errnoSlot d.mem (word d.args 53)).toNat+4≤(Fread.dst c).toNat
  omega

/-- For a heap destination, disjointness from errno is proved at entry.
    The callback frame preserves the very FS word which locates that slot. -/
theorem heapReadRoom {c above initial id pages bytes pos left}
    (h : RegularFileRoom c above .tokenizer)
    (current : RegularRefillState c above .tokenizer initial id pages bytes c.mem)
    (cur : Cursor c.mem (Fread.fp c) id bytes pos left)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (ready : Fread.RegularReady c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (errno : NumDisjoint (Fread.dst c,(Fread.size c).toNat) (Musl.errnoSlot c.mem (word c.args 53),4)) :
    ReadRoom c left := by
  apply roomWithErrno h current cur whole ready.entry below dataDest tpDest statics
  intro n m log o v d past mode loop child _
  rw [current.callbackErrno h tpDest ready past mode loop child]
  exact errno

end ProvableZdr.Llama2c.BuildTokenizer.File
