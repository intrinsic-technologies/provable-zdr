import ProvableZdr.Llama2c.ChatLoop.Output.Route
import ProvableZdr.Llama2c.ChatLoop.Decode.Run
import ProvableZdr.Llama2c.ChatLoop.InputWindow

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Decode Musl.Fmt

private theorem decodeInput {s v u m tok base} (pass : Passed s false v u) (input : Decode.Input s v m tok base) :
    Decode.Input s u m tok base ∧ s.index u=s.index v ∧ Lookup.previous s u=Lookup.previous s v ∧ CalleeSavedKept v u := by
  have last : u[15]=v[15] := pass.previous.trans (by cases s <;> rfl)
  have choice : s.index u=s.index v := by cases s <;> simp only [Site.index,word,last,pass.next]
  have prev : Lookup.previous s u=Lookup.previous s v := by cases s <;> simp only [Lookup.previous,word,last,pass.bp]
  have sp : word u 4=word v 4 := congrArg (Value.get 64) pass.kept.stack
  have loc : Scan.bottom u=Scan.bottom v := by unfold Scan.bottom; rw [sp]
  have ptr : source s u m base=source s v m base := by unfold source; rw [choice]
  refine ⟨⟨?_,?_,?_,input.object,input.vocab,input.table,?_,?_,?_,?_,input.literal,?_,input.scanTable,?_,?_⟩,choice,prev,?_⟩
  · unfold Scan.Room; rw [loc]; exact input.room
  · rw [sp]; exact input.destination
  · rw [sp]; exact input.tokenizer
  · rw [ptr,choice]; exact input.text
  · rw [ptr]; exact input.nonnull
  · rw [ptr,choice,loc]; exact input.separate
  · intro x; rw [loc]; exact input.bytes x
  · rw [loc]; exact input.literalApart
  · rw [loc]; exact input.scanTableApart
  · rw [pass.kept.df]; exact input.df
  · exact ⟨congrArg (Value.get 64) pass.bx,congrArg (Value.get 64) pass.bp,congrArg (Value.get 64) pass.count,
      congrArg (Value.get 64) pass.kept.sampler,congrArg (Value.get 64) pass.kept.r14,congrArg (Value.get 64) last,pass.kept.controls⟩

/-- When the machine has exhausted the prompt and sampled a non-EOS ID,
    the same ID reaches the real vocabulary lookup, scanner and safe_printf
    filter. The scanner's actual entry and the complete write footprint reach
    the caller at the selected output block. -/
theorem decodedFrame {s v m tok base} (input : Decode.Input s v m tok base)
    (valid : (s.index v).toNat<32000) (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31)
    (exhausted : pending v=false) (ordinary : eos s v=false) (st : List (Frame KernelData))
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c)) :
    let bos := Lookup.previous s v==1
    ∃ c : ScanCall, ∃ w store, Scan.Checked c ∧ ScanOrigin s bos (word v 4)
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base)
        m (lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)])) c ∧
      StepsLe Img.image (B c+51) ((s.atPhase .finish Img.place_chat v m).withStack st)
        ((Filter.block s (if Filter.emits (Scan.outputBytes c.piece) then .print else .flush) w store).withStack st) ∧
      c.piece.bytes=(if bos then strip (Calls.Tokenizer.piece (s.index v).toNat) else Calls.Tokenizer.piece (s.index v).toNat) ∧
      Filter.pointer s w=Scan.outputPtr c.piece tok
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base) ∧
      CString store (Filter.pointer s w) (Scan.outputBytes c.piece) ∧ Scan.charge c.piece≤Spec.Llama2c.maxPiece ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ w[22]=v[22] ∧
      (s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32) ∧
      KeptBytes m store (lookupWrites s bos v++Scan.writes s bos v) := by
  obtain ⟨u,front,pass⟩ := route s v m st i n
  rw [exhausted,ordinary] at front; rw [exhausted] at pass
  obtain ⟨ready,id,prev,bank⟩ := decodeInput pass input
  obtain ⟨c,w,store,pre,origin,⟨j,bound,run⟩,piece,address,text,cap,sp,kept,df,sample,frame⟩ :=
    Decode.runWithEntry ready (id ▸ valid) scanner
  rw [id,prev] at piece
  have src : source s u m base=source s v m base := by unfold source; rw [id]
  rw [id,prev,src] at address origin
  have stack : word u 4=word v 4 := congrArg (Value.get 64) pass.kept.stack
  have inputs (bos : Bool) : lookupWrites s bos u++(Scan.slots s bos u++[(word u 4-8,8)])=
      lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)]) := by
    cases s <;> cases bos <;> simp [lookupWrites,Bos.writes,Scan.slots,stack]
  rw [inputs,stack] at origin
  have same (bos : Bool) : lookupWrites s bos u++Scan.writes s bos u=lookupWrites s bos v++Scan.writes s bos v := by
    cases s <;> cases bos <;> simp [lookupWrites,Bos.writes,Scan.writes,Scan.slots,Scan.bottom,stack]
  rw [prev,same] at frame
  have lead : StepsLe Img.image 6 _ ((Lookup.block s .index u m).withStack st) := front
  have path := lead.trans (show StepsLe Img.image j _ _ from ⟨j,Nat.le_refl _,run.append st⟩)
  exact ⟨c,w,store,pre,origin,path.mono (by omega),piece,address,text,cap,sp.trans stack,bank.trans kept,df.trans pass.kept.df,
    fun h => (sample h).trans (congrArg (fun r : Value => (r.get 64).setWidth 32) pass.next),
    frame⟩

theorem decoded {s v m tok base session H files phase} (input : Decode.Input s v m tok base)
    (valid : (s.index v).toNat<32000) (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31)
    (exhausted : pending v=false) (ordinary : eos s v=false) (st : List (Frame KernelData))
    (window : InputWindow session H files phase m)
    (apart : let bos := Lookup.previous s v==1
      Musl.Stdio.StackApart m files (lookupWrites s bos v++Scan.writes s bos v))
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c)) :
    let bos := Lookup.previous s v==1
    ∃ c : ScanCall, ∃ w store, Scan.Checked c ∧ ScanOrigin s bos (word v 4)
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base)
        m (lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)])) c ∧
      StepsLe Img.image (B c+51) ((s.atPhase .finish Img.place_chat v m).withStack st)
        ((Filter.block s (if Filter.emits (Scan.outputBytes c.piece) then .print else .flush) w store).withStack st) ∧
      c.piece.bytes=(if bos then strip (Calls.Tokenizer.piece (s.index v).toNat) else Calls.Tokenizer.piece (s.index v).toNat) ∧
      Filter.pointer s w=Scan.outputPtr c.piece tok
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base) ∧
      CString store (Filter.pointer s w) (Scan.outputBytes c.piece) ∧ Scan.charge c.piece≤Spec.Llama2c.maxPiece ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ w[22]=v[22] ∧
      (s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32) ∧
      KeptBytes m store (lookupWrites s bos v++Scan.writes s bos v) ∧ InputWindow session H files phase store := by
  obtain ⟨c,w,store,checked,origin,path,piece,ptr,text,small,sp,bank,df,token,frame⟩ :=
    decodedFrame input valid i n exhausted ordinary st scanner
  exact ⟨c,w,store,checked,origin,path,piece,ptr,text,small,sp,bank,df,token,frame,window.afterWrites frame apart⟩

end ProvableZdr.Llama2c.ChatLoop.Output
