import ProvableZdr.Llama2c.ChatLoop.Prompt.EncodeSite

namespace ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Fmt
set_option maxRecDepth 12000

def renderWrites (s : Site) (sp : BitVec 64) (len : Nat) :=
  (slots s sp++[(sp-8,8)])++[(sp+1168,len),(base sp,sprintfFrame)]

/-- The tokenizer and token-array slots are below the entire template and
    above sprintf's scratch and pushed return address. -/
theorem lowSlot {s sp m n len} (room : Room m sp) (frame : KeptBytes m n (renderWrites s sp len))
    (size : 0<len ∧ len≤1152) (i : Nat) (low : i+8≤48) :
    memLoad n (atOff sp i) 64=memLoad m (atOff sp i) 64 := by
  have rd := room.readAt (1328+i) 8 (by omega) (by decide)
  rw [offset] at rd
  have sep (j k : Nat) (fit : j+k≤3648) (pos : 0<k) (dj : 1328+i+8≤j ∨ j+k≤1328+i) :=
    room.apartAt (1328+i) 8 j k (by omega) fit (by decide) pos dj
  have local_ (j k : Nat) (start : 48≤j) (fit : j+k≤2320) (pos : 0<k) :
      Apart m (atOff sp i) 8 (atOff sp j) k := by
    have h := sep (1328+j) k (by omega) pos (by omega)
    rw [offset,offset] at h; exact h
  have push := sep 1320 8 (by decide) (by decide) (by omega)
  rw [offset,show base sp+BitVec.ofNat 64 1320=sp-8 by unfold base; bv_omega] at push
  have scratch := sep 0 sprintfFrame (by decide) (by decide) (by unfold sprintfFrame; omega)
  rw [offset,BitVec.add_zero] at scratch
  apply frame.load rd.1
  intro r member
  rcases List.mem_append.mp member with setup|callee
  · rcases List.mem_append.mp setup with slot|ret
    · cases s <;> simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at slot
      all_goals repeat' first | (rcases slot with h|slot) | (subst r; exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide))
      all_goals exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    · obtain rfl := List.mem_singleton.mp ret; exact push
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at callee
    rcases callee with rfl|rfl
    · exact local_ 1168 len (by decide) (by omega) size.1
    · exact scratch

/-- Callee entry facts expressed relative to the chat state before sprintf. -/
structure Handoff (s : Site) (v : Regs) (m : KernelData) (a : Regs) (n : KernelData) (bytes : Musl.Stdio.Formats.Bytes) : Prop where
  tokenizer : word a 7=memLoad m (word v 4+32) 64
  text : word a 6=word v 4+1168
  rendered : CString n (word a 6) bytes
  bos : word a 2=1
  eos : word a 1=0
  tokens : word a 8=memLoad m (word v 4+8) 64
  count : word a 9=word v 4+92
  rsp : word a 4=word v 4-8
  returnWord : memLoad n (word a 4) 64=retPC (repeated s)
  returnRead : Readable n (word a 4) 8
  countWritable : Writable Img.code n (word a 9) 4
  bx : word a 3=0
  bp : word a 5=word v 5
  r12 : word a 12=word v 12
  r13 : word a 13=word v 13
  r14 : word a 14=if repeated s then word v 14 else memLoad m (word v 4+8) 64
  r15 : word a 15=word v 15
  controls : savedControls a=savedControls v
  df : a[22]=v[22]
  savedDst : memLoad n (word v 4+48) 64=word v 4+1168
  savedFmt : memLoad n (word v 4+56) 64=word v 4+96

/-- From each of chat's three sprintf sites, reach the matching encode entry
    with the rendered prompt and the original tokenizer and allocation result. -/
theorem fromPromptWithEntry {B : PrintCall → Nat} (format : Print.SprintfObligation B) {s v m sys user}
    (e : Entry s v m) (src : Sources s v m sys user) :
    ∃ fmtArgs a n, let c := activation s v fmtArgs m sys user
      let bytes := s.format.render (firstArg s sys user) user
      Print.SprintfEntry c ∧ StepsLe Img.image (B c+29) (entry s v m) (called (repeated s) a n) ∧ Handoff s v m a n bytes ∧
        KeptBytes m n (renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) := by
  let sp := word v 4
  let bytes := s.format.render (firstArg s sys user) user
  obtain ⟨fa,o,pre,run,_,rsp,df,saved,dst,fmt,str,_,fr⟩ := renderWithEntry format e src
  have r : Room o.store sp := e.room.ofSpace fr.space
  have sz : bytes.length+1≤1057 := by
    cases s <;> simp only [bytes,Site.format,firstArg,Musl.Stdio.Formats.rendered_size] <;> simp <;>
      have := src.sysLen <;> have := src.userLen <;> omega
  have low (i : Nat) (fit : i+8≤48) := lowSlot (len:=bytes.length+1) e.room fr ⟨Nat.succ_pos _,by omega⟩ i fit
  obtain ⟨a,next,args,ret⟩ := enter s o.values o.store (rsp ▸ r)
  let n := memStore o.store (sp-8) (retPC (repeated s))
  rw [rsp] at next ret
  have push : KeptBytes o.store n [(sp-8,8)] := KeptBytes.store ..
  have count := (r.ofSpace push.space).writeAt (1328+92) 4 (by decide) (by decide)
  rw [offset] at count
  have read := (r.ofSpace push.space).readAt 1320 8 (by decide) (by decide)
  have apart := r.apartAt (1328+1168) (bytes.length+1) 1320 8 (by omega) (by decide) (Nat.succ_pos _) (by decide) (Or.inr (by decide))
  have addr : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
  rw [addr] at read
  rw [offset,addr] at apart
  have keepSlot (off : Nat) (fit : off+8≤2320) :
      memLoad n (sp+BitVec.ofNat 64 off) 64=memLoad o.store (sp+BitVec.ofNat 64 off) 64 := by
    have rd := r.readAt (1328+off) 8 (by omega) (by decide)
    have dj := r.apartAt (1328+off) 8 1320 8 (by omega) (by decide) (by decide) (by decide) (by omega)
    rw [offset] at rd
    rw [offset,addr] at dj
    exact push.load rd.1 (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact dj)
  have textBytes : CString n (sp+1168) bytes := Musl.Fmt.Print.stringAfterWrites str push
    (fun r h => by obtain rfl := List.mem_singleton.mp h; exact apart)
  have text : word a 6=sp+1168 := by
    rw [args.text,rsp]
    cases s with
    | first | system => exact dst
    | repeatUser => exact saved.1.trans (by simp [callerSaved,word,sp])
  have spEq := args.rsp.trans (congrArg (fun x : BitVec 64 => x-8) rsp)
  have countEq := args.count.trans (congrArg (fun x : BitVec 64 => x+92) rsp)
  have other : word (callerSaved s v) 5=word v 5 ∧ word (callerSaved s v) 12=word v 12 ∧
      word (callerSaved s v) 13=word v 13 ∧ word (callerSaved s v) 14=word v 14 ∧
      word (callerSaved s v) 15=word v 15 ∧ savedControls (callerSaved s v)=savedControls v := by
    cases s <;> simp [callerSaved,word,savedControls]
  refine ⟨fa,a,n,pre,(run.trans next).mono (by omega),?_,fr.trans push⟩
  refine ⟨?_,text,text ▸ textBytes,args.bos,args.eos,?_,countEq,spEq,ret,spEq ▸ read,countEq ▸ count,
    args.bx,(congrArg (Value.get 64) args.bp).trans (saved.2.1.trans other.1),
    (congrArg (Value.get 64) args.r12).trans (saved.2.2.1.trans other.2.1),
    (congrArg (Value.get 64) args.r13).trans (saved.2.2.2.1.trans other.2.2.1),?_,
    (congrArg (Value.get 64) args.r15).trans (saved.2.2.2.2.2.1.trans other.2.2.2.2.1),
    args.controls.trans (saved.2.2.2.2.2.2.trans other.2.2.2.2.2),args.df.trans df,(keepSlot 48 (by decide)).trans dst,(keepSlot 56 (by decide)).trans fmt⟩
  · rw [args.tokenizer,rsp]; exact low 32 (by decide)
  · rw [args.tokens,rsp]; exact low 8 (by decide)
  · rw [args.r14,rsp]; cases repeated s
    · exact low 8 (by decide)
    · exact saved.2.2.2.2.1.trans other.2.2.2.1

theorem fromPrompt {B : PrintCall → Nat} (format : Print.SprintfObligation B) {s v m sys user}
    (e : Entry s v m) (src : Sources s v m sys user) :
    ∃ fmtArgs a n, let c := activation s v fmtArgs m sys user
      let bytes := s.format.render (firstArg s sys user) user
      StepsLe Img.image (B c+29) (entry s v m) (called (repeated s) a n) ∧ Handoff s v m a n bytes ∧
        KeptBytes m n (renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) := by
  obtain ⟨fa,a,n,_,result⟩ := fromPromptWithEntry format e src
  exact ⟨fa,a,n,result⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
