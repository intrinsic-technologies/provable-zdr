import ProvableZdr.Llama2c.ChatLoop.Decode.LookupFrame
import ProvableZdr.Llama2c.ChatLoop.Decode.ScanDisplay

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open Compute.Greedy (Site)
open Musl.Fmt Musl.Stdio.Formats

def source (s : Site) (v : Regs) (m : KernelData) (base : BitVec 64) :=
  memLoad m (base+BitVec.ofNat 64 (8*(s.index v).toNat)) 64

/-- The tokenizer object and selected vocabulary allocation at the start
    of inlined decode, together with its local stack and ELF data. -/
structure Input (s : Site) (v : Regs) (m : KernelData) (tok base : BitVec 64) : Prop where
  room : Scan.Room v m
  destination : memLoad m (word v 4+56) 64=word v 4+96
  tokenizer : memLoad m (word v 4+32) 64=tok
  object : Readable m tok 8
  vocab : memLoad m tok 64=base
  table : Readable m base 256000
  text : CString m (source s v m base) (Calls.Tokenizer.piece (s.index v).toNat)
  nonnull : 0<(source s v m base).toNat
  separate : Apart m (source s v m base) ((Calls.Tokenizer.piece (s.index v).toNat).length+1) (Scan.bottom v) 1224
  bytes : ∀ x, CString m (byteAddress tok x) (single x) ∧
    Apart m (byteAddress tok x) ((single x).length+1) (Scan.bottom v) 1224
  literal : CString m scanFormatAddr scanFormat
  literalApart : Apart m scanFormatAddr (scanFormat.length+1) (Scan.bottom v) 1224
  scanTable : Musl.Fmt.Scan.TableAt m
  scanTableApart : Apart m Scan.tableBase 477 (Scan.bottom v) 1224
  df : v[22].get 1=0

/-- The guarded hardware activation at this scanner site and its actual
    pre-call write frame, relative to the original vocabulary lookup. -/
structure ScanOrigin (s : Site) (bos : Bool) (sp src : BitVec 64) (m : KernelData) (W : List Range) (c : ScanCall) : Prop where
  tag : c.ret=Scan.pc s bos
  rsp : c.rsp=sp-8
  text : word c.args 7=src
  format : word c.args 6=0x413077
  destination : word c.args 2=sp+96
  memory : KeptBytes m c.mem W

/-- The two linked copies of decode, from the vocabulary lookup to the actual
    printf/fflush block. Only the scanner implementation is supplied by B2. -/
theorem runWithEntry {s v m tok base} (h : Input s v m tok base) (valid : (s.index v).toNat<32000)
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c)) :
    let bos := Lookup.previous s v==1
    ∃ c : ScanCall, ∃ w n, Scan.Checked c ∧ ScanOrigin s bos (word v 4)
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base)
        m (lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)])) c ∧ StepsLe Img.image (B c+45) (Lookup.block s .index v m)
        (Filter.block s (if Filter.emits (Scan.outputBytes c.piece) then .print else .flush) w n) ∧
      c.piece.bytes=(if bos then strip (Calls.Tokenizer.piece (s.index v).toNat) else Calls.Tokenizer.piece (s.index v).toNat) ∧
      Filter.pointer s w=Scan.outputPtr c.piece tok
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1
         else source s v m base) ∧
      CString n (Filter.pointer s w) (Scan.outputBytes c.piece) ∧ Scan.charge c.piece≤Spec.Llama2c.maxPiece ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ w[22]=v[22] ∧
      (s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32) ∧
      KeptBytes m n (lookupWrites s bos v++Scan.writes s bos v) := by
  let bos := Lookup.previous s v==1
  have slot := h.room.readAt (1120+32) 8 (by decide) (by decide)
  have wr := h.room.writeAt (1120+72) 4 (by decide) (by decide)
  rw [Scan.plus] at slot wr
  obtain ⟨p,u,n,start,bytes,str,live,store,frame,selected⟩ :=
    prepare s valid slot h.tokenizer h.object h.vocab h.table h.text (fun _ => wr) (outsideLookup h.room h.separate s true)
  have sp : word u 4=word v 4 := congrArg (Value.get 64) live.kept.2.1
  have loc : Scan.bottom u=Scan.bottom v := by simp [Scan.bottom,sp]
  have area : Scan.Room u n := by rw [Scan.Room,loc]; exact h.room.ofSpace frame.space
  have fmt := Trinkle.unchangedString h.literal frame (outsideLookup h.room h.literalApart s bos)
  have table := Scan.tableAfterWrites h.scanTable frame (outsideLookup h.room h.scanTableApart s bos)
  obtain ⟨_,dest⟩ := lookupSlot h.room frame 56 (by decide)
  obtain ⟨_,tokSlot⟩ := lookupSlot h.room frame 32 (by decide)
  have ptr := Scan.selected h.text h.nonnull h.separate bos
  change Filter.pointer s u=(if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1
    else source s v m base) at selected
  rw [← selected,← bytes] at ptr
  have entry : Scan.Input s u n p := ⟨area,sp ▸ dest.trans h.destination,str,fmt,
    loc ▸ Apart.of_space' frame.space ptr.2,loc ▸ Apart.of_space' frame.space h.literalApart⟩
  have checked := Scan.checked entry bos (live.df ▸ h.df) ptr.1 table (loc ▸ Apart.of_space' frame.space h.scanTableApart)
  have token (sub : s=.subsequent) (first : bos=true) :
      memLoad n (word u 4+72) 32=(word u 1).setWidth 32 := by
    change n=(if bos then Bos.save s v m else m) at store
    simp only [first,↓reduceIte] at store
    rw [sp,store,show word u 1=word v 1 from congrArg (Value.get 64) (live.token sub)]
    subst s; exact savedToken h.room
  have pairs (x : UInt8) : CString n (byteAddress tok x) (single x) ∧
      Apart n (byteAddress tok x) ((single x).length+1) (Scan.bottom u) 1224 := by
    have pair := h.bytes x
    exact ⟨Trinkle.unchangedString pair.1 frame (outsideLookup h.room pair.2 s bos),loc ▸ Apart.of_space' frame.space pair.2⟩
  obtain ⟨w,z,finish,address,text,lastSp,abi,df,idx,remaining⟩ :=
    Scan.display bos entry ptr.1 token (sp ▸ tokSlot.trans h.tokenizer) pairs (scanner _ checked)
  have firstABI : CalleeSavedKept v u := by
    obtain ⟨a,_,b,c,d,e,f,g⟩ := live.kept
    exact ⟨congrArg (Value.get 64) a,congrArg (Value.get 64) b,congrArg (Value.get 64) c,
      congrArg (Value.get 64) d,congrArg (Value.get 64) e,congrArg (Value.get 64) f,g⟩
  have footprint : Scan.writes s bos u=Scan.writes s bos v := by
    cases s <;> cases yes : bos <;> simp [Scan.writes,Scan.slots,sp,loc]
  let c := Scan.activation s bos u n p
  have arg : word c.args 7=Filter.pointer s u := by cases s <;> rfl
  have output : word c.args 2=word u 4+96 := entry.dest
  have writes : Scan.slots s bos u=Scan.slots s bos v := by cases s <;> cases bos <;> simp [Scan.slots,sp]
  have call := Scan.callFrame s bos u n
  rw [writes,sp] at call
  have origin : ScanOrigin s bos (word v 4)
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1 else source s v m base)
        m (lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)])) c :=
    ⟨Scan.ret (Scan.localGuards entry.room).2.2.2,by change word u 4-8=_; rw [sp],arg.trans selected,rfl,
      output.trans (congrArg (·+96) sp),frame.trans call⟩
  exact ⟨c,w,z,checked,origin,(start.trans finish).mono (by dsimp only [c]; omega),bytes,address.trans (congrArg (Scan.outputPtr p tok) selected),text,
    (Scan.releaseCharge valid bos bytes).1,lastSp.trans sp,firstABI.trans abi,df.trans live.df,
    fun sub => (idx sub).trans (congrArg (fun x : Value => (x.get 64).setWidth 32) (live.token sub)),
    frame.trans (footprint ▸ remaining)⟩

theorem run {s v m tok base} (h : Input s v m tok base) (valid : (s.index v).toNat<32000)
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c)) :
    let bos := Lookup.previous s v==1
    ∃ c : ScanCall, ∃ w n, StepsLe Img.image (B c+45) (Lookup.block s .index v m)
        (Filter.block s (if Filter.emits (Scan.outputBytes c.piece) then .print else .flush) w n) ∧
      c.piece.bytes=(if bos then strip (Calls.Tokenizer.piece (s.index v).toNat) else Calls.Tokenizer.piece (s.index v).toNat) ∧
      Filter.pointer s w=Scan.outputPtr c.piece tok
        (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32 then source s v m base+1
         else source s v m base) ∧
      CString n (Filter.pointer s w) (Scan.outputBytes c.piece) ∧ Scan.charge c.piece≤Spec.Llama2c.maxPiece ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ w[22]=v[22] ∧
      (s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32) ∧
      KeptBytes m n (lookupWrites s bos v++Scan.writes s bos v) := by
  obtain ⟨c,w,n,_,_,rest⟩ := runWithEntry h valid scanner
  exact ⟨c,w,n,rest⟩

end ProvableZdr.Llama2c.ChatLoop.Decode
