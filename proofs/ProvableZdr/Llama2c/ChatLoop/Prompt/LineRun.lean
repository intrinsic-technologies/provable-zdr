import ProvableZdr.Llama2c.ChatLoop.Prompt.LineCall
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Musl.Fn.Direction

namespace ProvableZdr.Llama2c.ChatLoop.Guide.LineCall
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
open Prompt (Line)
set_option maxRecDepth 16000

def finished (s : Site) (v : Regs) (m : KernelData) (p : BitVec 64) (body : List UInt8) :=
  Line.stripped (pushed s v m) p body

structure ResultRegs (s : Site) (v w : Regs) (p : BitVec 64) : Prop where
  bx : word w 3=if s=.again then p else word v 3
  r14 : word w 14=if s=.first then p else word v 14
  bp : word w 5=word v 5
  r12 : word w 12=word v 12
  r13 : word w 13=word v 13
  r15 : word w 15=word v 15
  controls : savedControls w=savedControls v

/-- Complete the successful fgets path in the three inlined read_stdin
    copies, including the linked strlen on the actual post-push store. -/
theorem successful (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {p body}
    (line : Line m p body) (returned : word v 0≠0) (ptr : pointer s v m=p)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (local_ : Readable m (word v 4+16) 8)
    (apart : Apart m p 512 (word v 4-8) 8) :
    ∃ w, StepsLe Img.image (5*(body.length+1)+31) (result s v m st)
        (Strip.block s .next w (finished s v m p body) st) ∧
      CString (finished s v m p body) p body ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧
      Strip.base s w=p ∧ ResultRegs s v w p ∧ KeptBytes m (finished s v m p body) [(word v 4-8,8),(p+BitVec.ofNat 64 body.length,1)] := by
  obtain ⟨u,front,k,df⟩ := check s v m st
  rw [ite_eq_right returned] at front
  have rsp : word u 4=word v 4 := congrArg (Value.get 64) k.2.1
  have pointerEq : pointer s u m=p := by
    cases s with
    | system => exact (congrArg (Value.get 64) k.1).trans ptr
    | first | again => simpa only [pointer,reduceCtorEq,↓reduceIte,rsp] using ptr
  have storeEq : pushed s u m=pushed s v m := by unfold pushed; rw [rsp]
  have frame : KeptBytes m (pushed s v m) [(word v 4-8,8)] := KeptBytes.store ..
  have after_ := line.afterWrites frame (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact apart)
  obtain ⟨a,step,args⟩ := call s u m st (rsp ▸ slot) (rsp ▸ local_)
  let c : Strlen.Context := ⟨⟨a,pushed s u m⟩,body.length+1⟩
  have ret : c.ret=pc s := by
    change memLoad (pushed s u m) (word a 4) 64=pc s
    rw [args.rsp,storeEq,rsp]
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ slot.write
  have pre : Strlen.spec.pre c a (pushed s u m) := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,?_⟩,?_⟩
    · change Readable (pushed s u m) (word a 4) 8
      rw [args.rsp,rsp,storeEq]; exact (slot.store _ (pc s)).read
    · rw [ret]; cases s <;> decide
    · change Strlen.Span (pushed s u m) (word a 7) (body.length+1)
      rw [args.text,pointerEq,storeEq]; exact after_.strlenSpan
  obtain ⟨o,post,back⟩ := StepsLe.call (t:=measuring s u m st) (c:=c) Strlen.within lookup step pre
  obtain ⟨abi,memory,len⟩ := post
  have accept : Frame.accepts (some ⟨64,pc s⟩) o.tag=true := by rw [abi.1,ret]; simp
  have exitBlock : (ir Img.place_chat).blocks (Strip.label s .length)=some (Strip.codeAt s .length Img.place_chat) := by cases s <;> rfl
  have go := back (Strip.block s .length o.values o.store st) accept (Thread.enter_of_blocks lookup exitBlock ..)
  have cost : max 1 ((counts (callLabel s)).length-0)≤3 := by cases s <;> decide
  have df' : o.values[22]=u[22] := by
    cases s <;> exact Basic.Direction.steps Basic.Direction.frozen lookup (by rfl) go
  have sp' : word o.values 4=word v 4 := by
    apply abi.2.1.trans; change word a 4+8=word v 4; rw [args.rsp,rsp]; bv_omega
  have bank : Strip.base s o.values=Strip.base s a := by
    cases s with
    | first => exact abi.2.2.2.2.2.2.1
    | system | again => exact abi.2.2.1
  have e : o.store=pushed s v m := memory.trans storeEq
  have src : Line o.store p body := e ▸ after_
  obtain ⟨w,strip,kept,direction,text⟩ := Strip.run s o.values o.store st src (bank.trans (args.live.trans pointerEq)) len
  have keptPtr : Strip.base s w=Strip.base s o.values := by
    cases s with
    | first => exact congrArg (Value.get 64) kept.2.2.2.2.2.1
    | system | again => exact congrArg (Value.get 64) kept.1
  have preserve5 := (congrArg (Value.get 64) kept.2.2.1).trans abi.2.2.2.1
  have preserve12 := (congrArg (Value.get 64) kept.2.2.2.1).trans abi.2.2.2.2.1
  have preserve13 := (congrArg (Value.get 64) kept.2.2.2.2.1).trans abi.2.2.2.2.2.1
  have preserve15 := (congrArg (Value.get 64) kept.2.2.2.2.2.2.1).trans abi.2.2.2.2.2.2.2.1
  have bx : word w 3=(if s=.again then pointer s u m else word u 3) := (congrArg (Value.get 64) kept.1).trans (abi.2.2.1.trans args.bx)
  have r14 : word w 14=(if s=.first then pointer s u m else word u 14) := (congrArg (Value.get 64) kept.2.2.2.2.2.1).trans (abi.2.2.2.2.2.2.1.trans args.r14)
  have regs : ResultRegs s v w p :=
    ⟨by simpa only [pointerEq,show word u 3=word v 3 from congrArg (Value.get 64) k.1] using bx,
     by simpa only [pointerEq,show word u 14=word v 14 from congrArg (Value.get 64) k.2.2.2.2.2.1] using r14,
     preserve5.trans (congrArg (Value.get 64) (args.bp.trans k.2.2.1)),
     preserve12.trans (congrArg (Value.get 64) (args.r12.trans k.2.2.2.1)),
     preserve13.trans (congrArg (Value.get 64) (args.r13.trans k.2.2.2.2.1)),
     preserve15.trans (congrArg (Value.get 64) (args.r15.trans k.2.2.2.2.2.2.1)),
     kept.2.2.2.2.2.2.2.trans (abi.2.2.2.2.2.2.2.2.trans (args.saved.trans k.2.2.2.2.2.2.2))⟩
  rw [e] at go strip text
  have path := (front.trans go).trans strip
  refine ⟨w,path.mono ?_,text,(congrArg (Value.get 64) kept.2.1).trans sp',direction.trans (df'.trans df),
    keptPtr.trans (bank.trans (args.live.trans pointerEq)),regs,frame.trans (KeptBytes.store ..)⟩
  change 2+(max 1 ((counts (callLabel s)).length-0)+(5*(body.length+1)+18+1))+7≤5*(body.length+1)+31
  omega

theorem eof (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (zero : word v 0=0) :
    ∃ w, StepsLe Img.image 2 (result s v m st) (Strip.block s .next w m st) ∧ Keep v w ∧ w[22]=v[22] := by
  obtain ⟨w,path,keep,df⟩ := check s v m st
  exact ⟨w,by simpa only [zero,↓reduceIte] using path,keep,df⟩

end ProvableZdr.Llama2c.ChatLoop.Guide.LineCall
