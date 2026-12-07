import ProvableZdr.Llama2c.BuildTokenizer.FileStreamsFrame
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint

/-- A live tokenizer FILE retains the builtin streams and both list links
    through every mode change, refill, and short return of this fread. -/
theorem persistent {c above initial id pages bytes E tp}
    (h : RegularFileRoom c above .tokenizer) (geo : StdioLayout E tp c.rsp 2208 above)
    (start : RegularRefillState c above .tokenizer initial id pages bytes c.mem)
    (whole : Writable Img.code c.mem (Fread.fp c) allocationBytes) (ready : Fread.RegularReady c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (dataFile : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (slabDest : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst c,(Fread.size c).toNat))
    (slabFile : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.fp c,allocationBytes))
    (fixed : Musl.errnoSlot c.mem (word c.args 53)=0x4180ac) :
    Fread.Persistent c [⟨Fread.fp c,.tokenizer⟩] := by
  refine ⟨h.retained below dataDest dataFile,h.modeRoom rfl,
    retainStreams h geo slabDest slabFile (fun _ hw => modeStreamWrite h hw),?_⟩
  intro n m log past o mode v loop a child callback
  obtain ⟨bound,here⟩ := start.history h whole ready.entry below dataDest tpDest dataFile past
  have live := here.oriented h mode child
  have lt : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound
    intro eq; apply callback.input.positive
    rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
  have buf := callback.input.buffer
  rw [child.file,live.file.buf] at buf
  have bufEq : a.buf=regularBuf c := buf.symm
  have fs := callbackFS loop child
  have tls : Tls a.caller.mem (word a.caller.args 53) c.rsp 2208 above := fs ▸ live.tls
  have access := h.callbackAccess child live.view lt whole tls (fs ▸ tpDest) (fs ▸ live.tpFile)
    (fs ▸ live.tpErrno) (fs ▸ live.errnoFile)
  constructor
  · intro w hw
    have apart := access.2 w (bufEq ▸ hw)
    rw [child.file] at apart
    exact Apart.of_space' live.view.symm apart
  · apply retainStreams h geo slabDest slabFile
    intro w hw
    rcases h.callbackFields child lt w (bufEq ▸ hw) with st|out|field|err
    · left
      change (c.rsp-BitVec.ofNat 64 2208).toNat≤w.1.toNat ∧ w.1.toNat+w.2≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)
      rw [h.window.base]; have := h.window.low; omega
    · exact .inr (.inl ⟨by dsimp; omega,out.2⟩)
    · exact .inr (.inr (.inl field))
    · have prep := (callbackPreparedTls (buf:=regularBuf c) child (h.window.of_space live.view) tls).2
      rw [prep,start.callbackErrno h tpDest ready past mode loop child,fixed] at err
      exact .inr (.inr (.inr err))

end ProvableZdr.Llama2c.BuildTokenizer.File
