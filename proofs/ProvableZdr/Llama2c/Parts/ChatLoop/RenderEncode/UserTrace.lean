import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.Short
import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.FormatTrace

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.ChatLoop Prompt Musl.Fmt Musl.Stdio.Formats Img.Fn.chat Parts.Chat
open ForwardSite (lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem walkSteps {a b} (w : Walk a b) : ∃ n, StepsN Img.image n a b := by
  induction w with
  | nil => exact ⟨0,.zero _⟩
  | cons _ go _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n+1,.succ go h⟩

private theorem renderWithTrace {s v m sys user}
    (e : Prompt.Entry s v m) (src : Sources s v m sys user) :
    ∃ a, ∃ o : Output Value KernelData Reg.count, let c := activation s v a m sys user
      Print.SprintfEntry c ∧ Walk (entry s v m) (after s o.values o.store) ∧
      c.toCall.Returns o ∧ word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      CalleeSavedKept (callerSaved s v) o.values ∧
      memLoad o.store (word v 4+48) 64=word v 4+1168 ∧ memLoad o.store (word v 4+56) 64=word v 4+96 ∧
      CString o.store (word v 4+1168) (s.format.render (firstArg s sys user) user) ∧
      word o.values 0=BitVec.ofNat 64 (s.format.render (firstArg s sys user) user).length ∧
      KeptBytes m o.store ((Prompt.slots s (word v 4)++[(word v 4-8,8)])++
        [(word v 4+1168,(s.format.render (firstArg s sys user) user).length+1),(base (word v 4),Musl.Fmt.sprintfFrame)]) := by
  obtain ⟨a,step,pass⟩ := setup e
  let c := activation s v a m sys user
  have pre := ready e pass src
  obtain ⟨child,o,entered,⟨j,last,_,route,done_⟩,post⟩ := Musl.Fmt.Print.sprintfWithin c a c.mem ⟨⟨rfl,rfl⟩,pre⟩
  obtain ⟨result,frame⟩ := post
  obtain ⟨abi,str,len⟩ := result
  have ret : c.ret=s.pc := returnAddress e.room pass
  have accept : Frame.accepts (some ⟨64,s.pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have dest : (Musl.Fmt.Print.output c).1=word v 4+1168 := pass.dst
  have size : (Musl.Fmt.Print.output c).2=(s.format.render (firstArg s sys user) user).length+1 := rfl
  have rsp : c.rsp=word v 4-8 := pass.rsp
  have scratch : Musl.Fmt.Print.scratch c=(base (word v 4),Musl.Fmt.sprintfFrame) := by
    unfold Musl.Fmt.Print.scratch; rw [rsp]; unfold base Musl.Fmt.sprintfFrame; congr 1; bv_omega
  have out : Musl.Fmt.Print.output c=(word v 4+1168,(s.format.render (firstArg s sys user) user).length+1) := Prod.ext dest size
  have body : (ir Img.place_chat).blocks s.back=some s.afterBody := by cases s <;> rfl
  let st : List (Frame KernelData) := [.call "chat" s.back (some ⟨64,s.pc⟩)]
  have sf : ChatFrames st := by
    rintro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,Or.inl (by decide),True.intro⟩
  obtain ⟨path,srcPoint⟩ := formatTrace entered route
  have setup : (entry s v m).blockStep Img.image = .next (child.withStack (child.stack++st)) := by
    rw [step]
    change Thread.Outcome.ofOption (Thread.enterFn Img.image "sprintf" a c.mem ([]++st)) = _
    rw [Thread.enterFn_stack,entered,Thread.enterFn_stack_eq entered]
    rfl
  obtain ⟨empty,retStep⟩ := step_done_withStack done_ st
  have returned : (last.withStack (last.stack++st)).step Img.image = .next (after s o.values o.store) := by
    rw [empty,List.nil_append,retStep]
    change Thread.ret Img.image (.call "chat" s.back (some ⟨64,s.pc⟩)::[]) o = _
    rw [Thread.ret_call_of_accepts accept,Thread.enter_of_blocks lookup body]
    rfl
  have endPoint : Point (last.withStack (last.stack++st)) :=
    ⟨srcPoint.member,srcPoint.reach,by change ChatFrames (last.stack++st); rwa [empty],srcPoint.fn,srcPoint.pc,srcPoint.writes⟩
  have go := (setupWalk (StepsN.of_blockStep lookup setup)).trans
    ((path.append st sf).trans (.cons endPoint returned (.nil _)))
  obtain ⟨n,steps⟩ := walkSteps go
  have df : o.values[22]=v[22] := by
    cases s <;> exact Basic.Direction.steps Basic.Direction.frozen lookup (by rfl) (⟨n,Nat.le_refl _,steps⟩ : StepsLe Img.image n _ _)
  have frame0 : KeptBytes m c.mem (Prompt.slots s (word v 4)++[(word v 4-8,8)]) := (filledFrame s _ m).trans (KeptBytes.store ..)
  have keptSlots := resumeSlots e pass src frame
  change KeptBytes c.mem o.store [Musl.Fmt.Print.output c,Musl.Fmt.Print.scratch c] at frame
  rw [out,scratch] at frame
  exact ⟨a,o,pre,go,
    abi,abi.2.1.trans (rsp ▸ BitVec.sub_add_cancel ..),df,pass.saved.trans abi.2.2,
    keptSlots.1,keptSlots.2,dest ▸ str,len,frame0.trans frame⟩

open Prompt.Encode in
private theorem fromPromptTrace {s v m sys user}
    (e : Prompt.Entry s v m) (src : Sources s v m sys user) :
    ∃ fmtArgs a n, let c := activation s v fmtArgs m sys user
      let bytes := s.format.render (firstArg s sys user) user
      Print.SprintfEntry c ∧ Walk (entry s v m) (called (repeated s) a n) ∧ Handoff s v m a n bytes ∧
        KeptBytes m n (renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) := by
  let sp := word v 4
  let bytes := s.format.render (firstArg s sys user) user
  obtain ⟨fa,o,pre,run,_,rsp,df,saved,dst,fmt,str,_,fr⟩ := renderWithTrace e src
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
  obtain ⟨countSteps,le,path⟩ := next
  refine ⟨fa,a,n,pre,run.trans (afterWalk path le),?_,fr.trans push⟩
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

private theorem original {s v w m a n bytes} (keep : Keep v w) (df : w[22]=v[22]) (h : Prompt.Encode.Handoff s w m a n bytes) :
    Prompt.Encode.Handoff s v m a n bytes := by
  have sp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  have r14 : word w 14=word v 14 := congrArg (Value.get 64) keep.2.2.2.2.2.1
  exact ⟨sp ▸ h.tokenizer,sp ▸ h.text,h.rendered,h.bos,h.eos,sp ▸ h.tokens,sp ▸ h.count,sp ▸ h.rsp,
    h.returnWord,h.returnRead,h.countWritable,h.bx,h.bp.trans (congrArg (Value.get 64) keep.2.2.1),
    h.r12.trans (congrArg (Value.get 64) keep.2.2.2.1),h.r13.trans (congrArg (Value.get 64) keep.2.2.2.2.1),
    by simpa only [sp,r14] using h.r14,h.r15.trans (congrArg (Value.get 64) keep.2.2.2.2.2.2.1),
    h.controls.trans keep.2.2.2.2.2.2.2,h.df.trans df,sp ▸ h.savedDst,sp ▸ h.savedFmt⟩

theorem userTrace (again : Bool) (v : Regs) (m : KernelData) {sys user : List UInt8}
    (system : again=false → CString m (word v 4+144) sys)
    (e : Prompt.Entry (Guide.template again sys) v m) (src : Sources (Guide.template again sys) v m sys user) :
    ∃ args k, let s := Guide.template again sys
      let bytes := s.format.render (firstArg s sys user) user
      Walk (Guide.Strip.block (Guide.userSite again) .next v m []) (Prompt.Encode.called (Prompt.Encode.repeated s) args k) ∧
        Prompt.Encode.Handoff s v m args k bytes ∧
        KeptBytes m k (Prompt.Encode.renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) := by
  have route : ∃ w, Walk (Guide.Strip.block (Guide.userSite again) .next v m [])
      (entry (Guide.template again sys) w m) ∧ Keep v w ∧ w[22]=v[22] := by
    cases again with
    | false =>
      obtain ⟨w,⟨_,bound,path⟩,reg,flag⟩ := Guide.nextFormat v m [] (system rfl)
      exact ⟨w,firstWalk path bound,reg,flag⟩
    | true => exact ⟨v,.nil _,Keep.refl _,rfl⟩
  obtain ⟨w,pre,keep,df⟩ := route
  obtain ⟨e',s'⟩ := Guide.formatInputs e src keep df
  obtain ⟨_,args,k,_,path,hand,mem⟩ := fromPromptTrace e' s'
  have sp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  exact ⟨args,k,pre.trans path,original keep df hand,by simpa only [sp] using mem⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
