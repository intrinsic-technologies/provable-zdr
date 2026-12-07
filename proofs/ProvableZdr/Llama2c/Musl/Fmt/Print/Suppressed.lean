import ProvableZdr.Llama2c.Musl.Fmt.Print.SuppressedLiteral
import ProvableZdr.Llama2c.Musl.Fmt.Print.SuppressedDirective
import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutFormat

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

private theorem keptTimer {m k ws} (h : KeptBytes m k ws) (nt : NoArmedTimer m) : NoArmedTimer k := by
  obtain ⟨_,eq⟩ := h.eq
  unfold NoArmedTimer at *; rwa [eq]

/-- The pure F_ERR path has only its prologue stores and, for a conversion,
    the parser's stack and vararg-cursor stores. -/
def SuppressedFrame (c : Call) (m : KernelData) : Prop :=
  ∃ k, KeptBytes c.mem k [(coreBase c,328)] ∧
    (m=k ∨ KeptBytes k m (argumentWrites (coreBase c) (word c.args 2)))

set_option maxHeartbeats 900000 in
theorem suppressedFrame {c t} (h : SuppressedEntry t c) :
    Runs 900 (block 0 Fn.printf_core.b0 c.args c.mem) (fun o =>
      c.Returns o ∧ o.values[22]=c.args[22] ∧ SuppressedFrame c o.store ∧
      word o.values 0=(match t with | .assistant => 11 | .piece .. => 0xffffffff)) := by
  let B := coreBase c
  have sp : c.rsp=B+328#64 := by unfold B coreBase; bv_omega
  have nonnull : word c.args 7≠0 := h.stdout ▸ (by decide : Stdio.stdout≠0)
  cases t with
  | assistant =>
    have text : DryText c B (word c.args 6) (label++[]) := (by decide +kernel : StdoutFormat.assistant.template.bytes=label++[]) ▸ h.text
    obtain ⟨v,m,first,saved,foot,file,va,stack,bp,cursor,count,len,past,df,ctrl⟩ :=
      suppressedLiteral c B h.room sp text (by decide +kernel) (by decide +kernel) (.inl rfl)
        (by decide +kernel) nonnull h.read h.bad h.apart
    obtain ⟨w,_,path,regs,rfl,wcount,wpast,wptr⟩ := literalAdvance (m:=m) len (by decide +kernel) (by decide +kernel)
    have end_ := (dropText label (text.afterWrites foot)).head
    have head : HeadRegs w B (word c.args 6+u64 label.length) 0 label.length :=
      ⟨(congrArg (Value.get 64) regs.sp).trans stack,(congrArg (Value.get 64) regs.bp).trans bp,
        wptr.trans cursor,(congrArg (Value.get 64) wcount).trans count,(congrArg (Value.get 64) wpast).trans past⟩
    obtain ⟨o,run,abi,store,value,last⟩ := loopFinish head saved h.ret (file ▸ nonnull)
      (by decide +kernel) end_.1 end_.2 (regs.ctrl.trans ctrl)
    exact ⟨o,((first.trans path).exec run).mono (by decide +kernel),abi,(last.trans regs.df).trans df,
      ⟨_,foot,.inl store⟩,by change word o.values 0=11#64; rw [value,labelLength]⟩
  | piece p bs =>
    let fmt := word c.args 6
    let ap := word c.args 2
    let suffix_ := PrintTemplate.piece.bytes
    have text : DryText c B fmt ([]++suffix_) := h.text
    have concrete : ProvableZdr.Llama2c.CString c.mem fmt [37,115] :=
      (by decide +kernel : ([]++PrintTemplate.piece.bytes)=([37,115] : Bytes)) ▸ text.text
    have letter := concrete.tail.head
    have atLetter : memLoad c.mem (fmt+1#64) 8=115#8 := letter.2
    have next : ((suffix_.headD 0).toBitVec=0#8 ∨ (suffix_.headD 0).toBitVec=37#8 ∧
        Readable c.mem (fmt+u64 (0:Nat)+1#64) 1 ∧ memLoad c.mem (fmt+u64 (0:Nat)+1#64) 8≠37#8) := by
      right; refine ⟨by decide +kernel,?_,?_⟩
      · simpa [u64] using letter.1
      · rw [show u64 0=0#64 by rfl,BitVec.add_zero,atLetter]; decide
    obtain ⟨v,m,first,saved,foot,file,va,stack,bp,cursor,count,len,_,df,ctrl⟩ :=
      suppressedLiteral c B h.room sp text (by decide +kernel) (by decide) next (by decide) nonnull h.read h.bad h.apart
    obtain ⟨w,m',path,regs,eq,wcount,wx,wl,_⟩ := literalDirective (m:=m) len
    subst m'
    have before : BeforeDirective w B fmt 0 :=
      ⟨(congrArg (Value.get 64) regs.sp).trans stack,(congrArg (Value.get 64) regs.bp).trans bp,
        (congrArg (Value.get 64) wx).trans (cursor.trans (BitVec.add_zero _)),
        (congrArg (Value.get 64) wl).trans len,(congrArg (Value.get 64) wcount).trans count⟩
    obtain ⟨i,base,parser⟩ := h.parse p bs rfl m foot file va
    obtain ⟨o,run,abi,store,value,last⟩ := suppressedDirective parser before h.ret saved (regs.ctrl.trans ctrl)
    have trace := fetchedWritesMem (ap:=ap) (k:=ArgKind.pointer) (i:=i) (base:=base) parser.room parser.stack
    exact ⟨o,((first.trans path).exec run).mono (by decide),abi,(last.trans regs.df).trans df,
      ⟨m,foot,.inr (store ▸ trace)⟩,value⟩

theorem suppressedStdout {c t} (s : Session) (h : SuppressedEntry t c) (nt : NoArmedTimer c.mem) :
    Runs 900 (block 0 Fn.printf_core.b0 c.args c.mem) (fun o =>
      c.Returns o ∧ o.values[22]=c.args[22] ∧ outputUsed s o.store=outputUsed s c.mem ∧ NoArmedTimer o.store ∧
      word o.values 0=(match t with | .assistant => 11 | .piece .. => 0xffffffff)) := by
  obtain ⟨o,run,abi,df,⟨k,first,last⟩,value⟩ := suppressedFrame h
  have meter := h.layout.quiet (s:=s) first (by meter_range)
  have timer := keptTimer first nt
  refine ⟨o,run,abi,df,?_,?_,value⟩
  · rcases last with eq | frame
    · rwa [eq]
    · exact ((h.layout.move first.space).quiet frame (by meter_range)).trans meter
  · rcases last with eq | frame
    · rwa [eq]
    · exact keptTimer frame timer

end ProvableZdr.Llama2c.Musl.Fmt.Print
