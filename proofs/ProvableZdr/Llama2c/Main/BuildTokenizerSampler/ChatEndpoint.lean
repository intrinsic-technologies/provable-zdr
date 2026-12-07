import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ChatObjects
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.LegPlans.Prepare
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

private theorem capturedChatRegs (s : KernelState) :
    let v := argsOf (Machine.ThreadContext.capture s)
    word v 4=reg s .rsp ∧ word v 5=reg s .rbp ∧ word v 3=reg s .rbx ∧
    word v 7=reg s .rdi ∧ word v 6=reg s .rsi ∧ word v 2=reg s .rdx ∧
    word v 1=reg s .rcx ∧ word v 8=reg s .r8 ∧ word v 9=reg s .r9 := by
  simp only [word,argsOf_get]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem fsFromChatSaved {a b : Regs} (h : savedControls a=savedControls b) :
    word a 53=word b 53 := congrArg Prod.fst h

/-- The register and stack inputs consumed by chat at its physical CALL entry. -/
theorem chatEndpoint {l ds H s z c frames} (before : SamplerBackSlot l ds H s)
    (args : LegPlans.ChatArgs (argsOf (Machine.ThreadContext.capture s)) s.external c)
    (ret : c.ret=0x401293)
    (rel : ThreadRel Img.instrs 0
      ⟨"chat",0,0,⟨c.args,Img.Fn.chat.b0 Img.place_chat,c.mem⟩,frames⟩ z) :
    ChatLoop.ChatSlot l H z ∧ Cut.chat.layout l z ∧ ChatLoop.mainBase z=reg s .rsp ∧
      reg z .rdi=reg s .rsp+80 ∧ reg z .rsi=reg s .rsp+368 ∧ reg z .rdx=reg s .rsp+48 ∧
      reg z .rcx=0 ∧ reg z .r8=0 ∧ reg z .r9=512 := by
  let base := reg s .rsp
  let v := argsOf (Machine.ThreadContext.capture s)
  have live : ∀ i∈([1,2,3,4,5,6,7,8,9,22,39,53] : List Nat), (i,i)∈entryMap (Img.Fn.chat.live 0) := by
    decide +kernel
  have copied (i : Nat) (hi : i<Reg.count) (known : i∈([1,2,3,4,5,6,7,8,9,22,39,53] : List Nat)) :
      c.args[i]=(argsOf (Machine.ThreadContext.capture z))[i] := by
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (rel.boundary.at_knows i i (live i known)).2
  have val (i : Nat) (hi : i<Reg.count) (known : i∈([1,2,3,4,5,6,7,8,9,22,39,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture z)) i hi=word c.args i hi :=
    congrArg (Value.get 64) (copied i hi known).symm
  have native : word v 4=base ∧ word v 3=reg s .rbx ∧ word v 5=reg s .rbp ∧ word v 0=reg s .rax := by
    simp only [v,word,argsOf_get]; exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨sp',bp',bx',di',si',dx',cx',r8',r9'⟩ := capturedChatRegs z
  have sp : reg z .rsp=c.rsp := sp'.symm.trans (val 4 (by decide) (by decide))
  have bp : reg z .rbp=base+368 := by
    rw [←bp',val 5 (by decide) (by decide),args.saved.bp,native.2.2.1,before.1.tokenizer]
  have bx : reg z .rbx=base+80 := by
    rw [←bx',val 3 (by decide) (by decide),args.saved.bx,native.2.1,before.1.transformer]
  have push : reg z .rsp=base-8 := sp.trans (args.stack.trans (congrArg (fun p : BitVec 64 => p-8) native.1))
  have stack : ChatLoop.mainBase z=base := by unfold ChatLoop.mainBase; rw [push,BitVec.sub_add_cancel]
  have fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078 := by
    rw [val 53 (by decide) (by decide),fsFromChatSaved (a:=c.args) (b:=v) args.saved.ctrl]
    exact before.1.fs
  have df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0 := by
    rw [←copied 22 (by decide) (by decide),args.df]
    exact before.1.df
  have mxcsr : MxcsrDefault z :=
    MxcsrDefault.of_savedControls args.saved.ctrl (copied 39 (by decide) (by decide)).symm before.1.control
  have stored : c.mem=z.external := rel.store
  have fr := args.writes
  have result := args.probabilities
  change KeptBytes s.external c.mem (Mode.chatWrites (word v 4)) at fr
  change memLoad c.mem (word v 4+56) 64=word v 0 at result
  rw [stored,native.1] at fr
  rw [stored,native.1,native.2.2.2] at result
  have slot := chatObjectsAtCall before fr stack bx bp fs df mxcsr result
  have lim : reg z .r9=512 := by
    rw [←r9',val 9 (by decide) (by decide),args.limit]
  have rd : Readable z.external (reg z .rsp) 8 := by rw [sp,←stored]; exact args.read
  have load : memLoad z.external (reg z .rsp) 64=0x401293 := by rw [sp,←stored]; exact ret
  have addr : (base-8)=(base+968)-976 := by bv_normalize
  have pos := before.1.heap.window.at_ (by decide : 976≤32712)
  change ((base+968)-976).toNat=(base+968).toNat-976 at pos
  have top := before.1.top
  have bound : (reg z .rsp).toNat+8≤AddressSpace.userAddressLimit := by
    rw [push,addr,pos]; dsimp only [base] at *; omega
  refine ⟨slot,⟨lim,wordOfLoad (s:=z) rd (by decide) bound load⟩,stack,?_,?_,?_,?_,?_,lim⟩
  · rw [←di',val 7 (by decide) (by decide),args.transformer,native.2.1,before.1.transformer]
  · rw [←si',val 6 (by decide) (by decide),args.tokenizer,native.2.2.1,before.1.tokenizer]
  · rw [←dx',val 2 (by decide) (by decide),args.sampler,native.1]
  · rw [←cx',val 1 (by decide) (by decide),args.user]
  · rw [←r8',val 8 (by decide) (by decide),args.system]

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
