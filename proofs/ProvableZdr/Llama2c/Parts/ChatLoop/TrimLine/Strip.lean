import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Walk

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt GuideGateway
open Guide Img.Fn.chat
open ForwardSite (lookup)
open Prompt (Line)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open Guide.Strip

private theorem testLength (s : Guide.Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (nz : word v 0≠0) :
    ∃ w, StepsLe Img.image 2 (block s .length v m st) (block s .last w m st) ∧
      Keep v w ∧ w[22]=v[22] ∧ word w 0=word v 0 := by
  have test : (testFlags (v[0].get 64 &&& v[0].get 64)).ZF.getD false=false := by
    change ((word v 0 &&& word v 0)==0)=false
    rw [BitVec.and_self,beq_eq_false_iff_ne]; exact nz
  have step : ∃ w, (block s .length v m st).blockStep Img.image=.next (block s .last w m st) ∧
      Keep v w ∧ w[22]=v[22] ∧ word w 0=word v 0 := by
    cases s <;> simp only [block,label,codeAt,Thread.blockStep_enter lookup]
    all_goals first | rw [b91_eval] | rw [b111_eval] | rw [b29_eval]
    all_goals
      simp only [test,Bool.false_eq_true,Bool.not_false,↓reduceIte,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,go,keep,df,len⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),keep,df,len⟩

private theorem testLF (s : Guide.Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (p : BitVec 64)
    (addr : base s v + word v 0 - 1=p) (read : Readable m p 1) (lf : memLoad m p 8=10) :
    ∃ w, StepsLe Img.image 3 (block s .last v m st) (block s .store w m st) ∧
      Keep v w ∧ w[22]=v[22] ∧ word w 0=p := by
  have step : ∃ w, (block s .last v m st).blockStep Img.image=.next (block s .store w m st) ∧
      Keep v w ∧ w[22]=v[22] ∧ word w 0=p := by
    cases s <;> simp only [block,label,codeAt,Thread.blockStep_enter lookup]
    all_goals first | rw [b92_eval] | rw [b112_eval] | rw [b81_eval]
    case' system => change v[3].get 64+v[0].get 64-1=p at addr
    case' first => change v[14].get 64+v[0].get 64-1=p at addr
    case' again => change v[3].get 64+v[0].get 64-1=p at addr
    all_goals
      rw [addr,ite_eq_left read,lf]
      change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,go,keep,df,ptr⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),keep,df,ptr⟩

private theorem writeNul (s : Guide.Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (p : BitVec 64)
    (ax : word v 0=p) (write : Writable Img.code m p 1) :
    ∃ w, StepsLe Img.image 2 (block s .store v m st) (block s .next w (memStore m p (0 : BitVec 8)) st) ∧
      Keep v w ∧ w[22]=v[22] := by
  have ax' : v[0].get 64=p := ax
  have wr : Writable Img.image.code m p 1 := write
  have step : ∃ w, (block s .store v m st).blockStep Img.image=.next (block s .next w (memStore m p (0 : BitVec 8)) st) ∧
      Keep v w ∧ w[22]=v[22] := by
    cases s <;> simp only [block,label,codeAt,Thread.blockStep_enter lookup]
    all_goals first | rw [b93_eval] | rw [b113_eval] | rw [b82_eval]
    all_goals
      simp only [ax',ite_eq_left wr,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,go,keep,df⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),keep,df⟩

/-- From the actual strlen return ForwardSite.block to the next chat phase, strip exactly
    the terminating LF. This also covers an empty prompt and a 510-byte body. -/
theorem stripRun {l} (s : Guide.Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (stk : ChatStack st) (files : Basic.Space.FilesApart m) {p body} (line : Line m p body) (ptr : base s v=p) (len : word v 0=BitVec.ofNat 64 (body.length+1)) :
    ∃ w, Walk l 7 (block s .length v m st) (block s .next w (Line.stripped m p body) st) ∧
      Keep v w ∧ w[22]=v[22] ∧ CString (Line.stripped m p body) p body := by
  have cap : body.length≤510 := line.ok.1
  have nz : word v 0≠0 := by
    rw [len]
    intro zero
    have nat : (BitVec.ofNat 64 (body.length+1)).toNat=0 := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show body.length+1<2^64 by omega)] at nat
    omega
  obtain ⟨u,one,k,d,ax⟩ := testLength s v m st nz
  have bp : base s u=base s v := by
    cases s with
    | system | again => exact congrArg (Value.get 64) k.1
    | first => exact congrArg (Value.get 64) k.2.2.2.2.2.1
  have end_ : base s u+word u 0-1=p+BitVec.ofNat 64 body.length := by rw [bp,ptr,ax,len,BitVec.ofNat_add]; bv_omega
  obtain ⟨x,two,g,e,atEnd⟩ := testLF s u m st _ end_ (line.room.readAt body.length 1 (by omega) (by decide)) line.newline
  obtain ⟨w,three,h,f⟩ := writeNul s x m st _ atEnd (line.room.writeAt body.length 1 (by omega) (by decide))
  have oneW := singleBlock (l := l) one rfl stk (by change 0+2 ≤ (counts (label s .length)).length; cases s <;> decide) (by
    cases s <;> simp only [block,codeAt]
    · check_file_body Img.Fn.chat.b91
    · check_file_body Img.Fn.chat.b111
    · check_file_body Img.Fn.chat.b29
    ) files
  have twoW := singleBlock (l := l) two rfl stk (by change 0+3 ≤ (counts (label s .last)).length; cases s <;> decide) (by
    cases s <;> simp only [block,codeAt]
    · check_file_body Img.Fn.chat.b92
    · check_file_body Img.Fn.chat.b112
    · check_file_body Img.Fn.chat.b81
    ) files
  have threeW := singleBlock (l := l) three rfl stk (by change 0+2 ≤ (counts (label s .store)).length; cases s <;> decide) (by
    cases s <;> simp only [block,codeAt]
    · check_file_body Img.Fn.chat.b93
    · check_file_body Img.Fn.chat.b113
    · check_file_body Img.Fn.chat.b82
    ) files
  exact ⟨w,(oneW.trans twoW).trans threeW,(k.trans g).trans h,f.trans (e.trans d),line.afterStrip.1⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
