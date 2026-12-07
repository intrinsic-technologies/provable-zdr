import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerRegisters
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerHeap
import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete

set_option maxRecDepth 18000

private theorem tokenizerLive :
    ∀ i ∈ ([2,3,4,5,6,12,13,14,22,39,53] : List Nat), (i,i) ∈ entryMap (Img.Fn.build_tokenizer.live 0) := by
  decide +kernel

/-- The linked build_tokenizer entry has B4's public payload. The lifted
arguments and store are related to the actual callee processor. -/
theorem tokenizerEndpoint {l ds H s z c frames} (before : TransformerBackSlot l ds H s)
    (builder : let v := argsOf (Machine.ThreadContext.capture s)
      LegPlans.BuilderArgs v s.external LegPlans.Site.tokenizer.pc (word v 4+368) (memLoad s.external (word v 4+16) 64)
        (word v 3) (word v 4+368) (word v 14) c)
    (size : word c.args 2=32000) (ret : c.ret=0x401220)
    (current : ThreadRel Img.instrs 0
      (Llama2c.BuildTokenizer.Build.block 0 Img.Fn.build_tokenizer.b0 c.args c.mem frames) z) :
    Llama2c.BuildTokenizer.Machine.TokenizerSlot l H z := by
  have phys : word (argsOf (Machine.ThreadContext.capture s)) 4 = reg s .rsp := by
    simp only [word,argsOf_get]; rfl
  have stack : c.rsp=reg s .rsp-8 := by rw [builder.stack,phys]
  have dst : c.mem=z.external := current.store
  have frame : KeptBytes s.external z.external [(reg s .rsp-8,8)] := by
    rw [←dst,builder.store,phys]; exact KeptBytes.store ..
  have pos := before.heap.window.at_ (by decide : 976≤32712)
  change ((reg s .rsp+968)-976).toNat = (reg s .rsp+968).toNat-976 at pos
  have addr : reg s .rsp-8=(reg s .rsp+968)-976 := by bv_normalize
  have top := before.top
  have space : c.rsp.toNat+8 ≤ AddressSpace.userAddressLimit := by
    rw [stack,addr,pos]; omega
  have read : Readable z.external c.rsp 8 := stack ▸ frame.readable before.mode.retRead
  have returnWord := wordOfLoad (s:=z) read (by decide) space
    (show memLoad z.external c.rsp (8*8)=0x401220 by rw [←dst]; exact ret)
  have know (i : Nat) (hi : i<Reg.count)
      (mem : i∈([2,3,4,5,6,12,13,14,22,39,53] : List Nat)) :
      c.args[i]=(argsOf (Machine.ThreadContext.capture z))[i] := by
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (current.boundary.at_knows i i (tokenizerLive i mem)).2
  have sp : c.rsp=reg z .rsp := by
    have g := congrArg (Value.get 64) (know 4 (by decide) (by decide))
    simpa only [argsOf_get] using! g
  have vocab : reg z .rdx=32000 := by
    have g : word c.args 2=reg z .rdx := by
      have h := congrArg (Value.get 64) (know 2 (by decide) (by decide))
      simpa only [argsOf_get] using! h
    exact g.symm.trans size
  have mainSP : reg z .rsp+8=reg s .rsp := by rw [←sp,stack,BitVec.sub_add_cancel]
  have other : ∀ i∈([3,5,6,12,13,14,22,39,53] : List Nat), i∈([2,3,4,5,6,12,13,14,22,39,53] : List Nat) :=
    by decide
  obtain ⟨saved,fs,df,mxcsr,obj,name⟩ :=
    tokenizerRegisters (fun i hi mem => know i hi (other i mem)) before.fs before.df builder
  have common := localsAfterPush before.toMainLocals frame (heapAfterTokenizerPush before.toMainLocals frame) saved fs df
  apply tokenizerSlotAfterPush before frame mainSP (mainSP ▸ common) (sp ▸ returnWord)
  · rw [vocab]; rfl
  · exact obj
  · exact name
  · exact mxcsr.trans before.control

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
