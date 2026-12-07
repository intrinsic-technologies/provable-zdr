import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Measure
import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Strip

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt GuideGateway
open Guide Img.Fn.chat
open ForwardSite (lookup)
open Prompt (Line)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open Guide.LineCall
open Musl.Stdio

/-- Complete the successful fgets path in the three inlined read_stdin
    copies, including the linked strlen on the actual post-push store. -/
theorem successfulRun {l} (s : Guide.Site) (v : Regs) (m : KernelData) (files : Basic.Space.FilesApart m) {p body}
    (line : Line m p body) (returned : word v 0≠0) (ptr : pointer s v m=p)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (local_ : Readable m (word v 4+16) 8)
    (apart : Apart m p 512 (word v 4-8) 8) :
    ∃ w, Walk l (5*(body.length+1)+31) (result s v m mainCaller)
        (Strip.block s .next w (finished s v m p body) mainCaller) ∧
      CString (finished s v m p body) p body ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧
      Strip.base s w=p ∧ ResultRegs s v w p ∧ KeptBytes m (finished s v m p body) [(word v 4-8,8),(p+BitVec.ofNat 64 body.length,1)] := by
  obtain ⟨u,front,k,df⟩ := check s v m mainCaller
  rw [ite_eq_right returned] at front
  have rsp : word u 4=word v 4 := congrArg (Value.get 64) k.2.1
  have pointerEq : pointer s u m=p := by
    cases s with
    | system => exact (congrArg (Value.get 64) k.1).trans ptr
    | first | again => simpa only [pointer,reduceCtorEq,↓reduceIte,rsp] using ptr
  have storeEq : Guide.LineCall.pushed s u m=Guide.LineCall.pushed s v m := by unfold Guide.LineCall.pushed; rw [rsp]
  have frame : KeptBytes m (Guide.LineCall.pushed s v m) [(word v 4-8,8)] := KeptBytes.store ..
  have after_ := line.afterWrites frame (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact apart)
  obtain ⟨a,step,args⟩ := call s u m mainCaller (rsp ▸ slot) (rsp ▸ local_)
  let c : Strlen.Context := ⟨⟨a,Guide.LineCall.pushed s u m⟩,body.length+1⟩
  have ret : c.ret=pc s := by
    change memLoad (Guide.LineCall.pushed s u m) (word a 4) 64=pc s
    rw [args.rsp,storeEq,rsp]
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ slot.write
  have pre : Strlen.spec.pre c a (Guide.LineCall.pushed s u m) := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,?_⟩,?_⟩
    · change Readable (Guide.LineCall.pushed s u m) (word a 4) 8
      rw [args.rsp,rsp,storeEq]; exact (slot.store _ (pc s)).read
    · rw [ret]; cases s <;> decide
    · change Strlen.Span (Guide.LineCall.pushed s u m) (word a 7) (body.length+1)
      rw [args.text,pointerEq,storeEq]; exact after_.strlenSpan
  obtain ⟨o,post,back⟩ := measureCall (l := l) s u m c a files step pre
  obtain ⟨abi,memory,len⟩ := post
  have accept : Frame.accepts (some ⟨64,pc s⟩) o.tag=true := by rw [abi.1,ret]; simp
  have exitBlock : (ir Img.place_chat).blocks (Strip.label s .length)=some (Strip.codeAt s .length Img.place_chat) := by cases s <;> rfl
  have go := back (Strip.block s .length o.values o.store mainCaller) accept (Thread.enter_of_blocks lookup exitBlock ..)
  have cost : max 1 ((counts (callLabel s)).length-0)≤3 := by cases s <;> decide
  have df' : o.values[22]=u[22] := by
    cases s <;> exact Basic.Direction.steps Basic.Direction.frozen lookup (by rfl) go.steps
  have sp' : word o.values 4=word v 4 := by
    apply abi.2.1.trans; change word a 4+8=word v 4; rw [args.rsp,rsp]; bv_omega
  have bank : Strip.base s o.values=Strip.base s a := by
    cases s with
    | first => exact abi.2.2.2.2.2.2.1
    | system | again => exact abi.2.2.1
  have e : o.store=Guide.LineCall.pushed s v m := memory.trans storeEq
  have src : Line o.store p body := e ▸ after_
  have afterFiles : Basic.Space.FilesApart o.store := by
    rw [e]
    exact (Files.store (value := pc s) (show Files m m from ⟨files,rfl,fun _ _ _ _ => rfl⟩) slot.write).1
  obtain ⟨w,strip,kept,direction,text⟩ := stripRun (l := l) s o.values o.store mainCaller mainStack afterFiles src (bank.trans (args.live.trans pointerEq)) len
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
  have path := ((resultWalk (l := l) mainStack files front).trans go).trans strip
  refine ⟨w,path.mono ?_,text,(congrArg (Value.get 64) kept.2.1).trans sp',direction.trans (df'.trans df),
    keptPtr.trans (bank.trans (args.live.trans pointerEq)),regs,frame.trans (KeptBytes.store ..)⟩
  change 2+(max 1 ((counts (callLabel s)).length-0)+(5*(body.length+1)+18+1))+7≤5*(body.length+1)+31
  omega

theorem caller {l before after p remaining phase} (site : Guide.Site) (v : Regs)
    (files : Basic.Space.FilesApart after.external) (out : PipeReadResult l before after p (word v 0) remaining phase)
    (nonzero : p ≠ 0) (ptr : LineCall.pointer site v after.external = p)
    (slot : Musl.Fmt.Region after.external (word v 4-8) 8) (local_ : Readable after.external (word v 4+16) 8)
    (apart : Apart after.external p 512 (word v 4-8) 8)
    (fileApart : ∀ j < 512, ∀ off ∈ ([8,16] : List Nat),
      ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
        Apart after.external (stdin+BitVec.ofNat 64 off) 8 w.1 w.2)
    (bufferApart : ∀ j < 512, ∀ i, (field after.external stdin 8 64).toNat+i <
      (field after.external stdin 16 64).toNat →
      ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
        Apart after.external (field after.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (read : Readable after.external p 512) (onFailure : word v 0 = 0 → Prompt.Sentinel after.external p) :
    ∃ w n, ∃ bytes : List UInt8, Walk l (5*511+31) (LineCall.result site v after.external mainCaller)
      (Strip.block site .next w n mainCaller) ∧ bytes.length < 512 ∧ CString n p bytes ∧
      (word v 0 ≠ 0 → remaining = (bytes ++ [10]) ++ phase.remaining l) ∧
      word w 4 = word v 4 ∧ w[22] = v[22] ∧ TrimReturn site v w after.external n p bytes ∧ ChatInputAt l {after with external := n} phase := by
  cases out with
  | line _ split line returned next =>
    obtain ⟨w, steps, text, rsp, flags, _, regs, frame⟩ :=
      successfulRun site v after.external files line (fun h => nonzero (returned.symm.trans h)) ptr slot local_ apart
    have cap := line.ok.1
    refine ⟨w, _, _, steps.mono (by omega), by omega, text, fun _ => split, rsp, flags, .line regs frame, ?_⟩
    apply PipeInputWindow.afterWrites next frame
    · exact frame.load (by decide) (fileApart _ (by omega) 8 (by decide))
    · exact frame.load (by decide) (fileApart _ (by omega) 16 (by decide))
    · exact bufferApart _ (by omega)
  | failed _ _ returned next =>
    obtain ⟨w, steps, keep, flags⟩ := LineCall.eof site v after.external mainCaller returned
    obtain ⟨bytes, bound, text⟩ := (onFailure returned).string read
    exact ⟨w, _, bytes, (resultWalk mainStack files steps).mono (by decide), bound, text, fun nz => False.elim (nz returned), congrArg (Value.get 64) keep.2.1, flags, .failed keep rfl, next⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
