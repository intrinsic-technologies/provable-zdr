import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerStores
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

private theorem fsKept {v w : Regs} (keep : CalleeSavedKept v w) : word w 53=word v 53 :=
  congrArg Prod.fst keep.2.2.2.2.2.2

private theorem live : ∀ i∈([3,4,5,7,12,13,14,22,39,53] : List Nat), (i,i) ∈ entryMap (Img.Fn.malloc.live 0) :=
  by decide +kernel

/-- The linked malloc entry has the freshly written sampler fields and the
same live transformer and tokenizer. Its own RSP, RDI and return word satisfy
the composition layout for this particular allocation. -/
theorem samplerEndpoint {l ds H s z c frames} (before : TokenizerBackSlot l ds H s)
    (args : LegPlans.SamplerArgs (argsOf (Machine.ThreadContext.capture s)) s.external c)
    (ret : c.ret=0x401240)
    (current : ThreadRel Img.instrs 0 ⟨"malloc",0,0,⟨c.args,Img.Fn.malloc.b0 Img.place_malloc,c.mem⟩,frames⟩ z) :
    SamplerSlot l H z ∧ Cut.sampler.layout l z := by
  let base := reg s .rsp
  have src : word (argsOf (Machine.ThreadContext.capture s)) 4=base := by simp only [word,argsOf_get]; rfl
  have get (i : Nat) (hi : i<Reg.count) (known : i∈([3,4,5,7,12,13,14,22,39,53] : List Nat)) :
      c.args[i]=(argsOf (Machine.ThreadContext.capture z))[i] := by
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (current.boundary.at_knows i i (live i known)).2
  have val (i : Nat) (hi : i<Reg.count) (known : i∈([3,4,5,7,12,13,14,22,39,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture z)) i hi=word c.args i hi :=
    congrArg (Value.get 64) (get i hi known).symm
  have stack : reg z .rsp=c.rsp := by
    have h := val 4 (by decide) (by decide)
    simpa only [word,argsOf_get] using! h
  have sp : reg z .rsp=base-8 := stack.trans (args.stack.trans (congrArg (fun a : Ptr => a-8) src))
  have atBase : reg z .rsp+8=base := by rw [sp,BitVec.sub_add_cancel]
  have mem : z.external=LegPlans.samplerMem base s.external := by rw [←current.store]; exact args.store.trans (congrArg (fun a => LegPlans.samplerMem a s.external) src)
  obtain ⟨W,fr,writes⟩ := samplerWriteSet base s.external
  rw [←mem] at fr
  have fs := ((val 53 (by decide) (by decide)).trans (fsKept args.saved)).trans before.1.fs
  have df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0 := by
    rw [←get 22 (by decide) (by decide),args.df]; exact before.1.df
  have mxcsr : MxcsrDefault z :=
    MxcsrDefault.of_savedControls args.saved.2.2.2.2.2.2 (get 39 (by decide) (by decide)).symm before.1.control
  have localMem := localsMemAfterStores before.1.toMainLocalsMem fr writes fs df
  obtain ⟨bx,bp,r12,r13,r14,_,_⟩ := args.saved
  have regs : reg z .rbx=reg s .rbx ∧ reg z .rbp=reg s .rbp ∧ reg z .r12=reg s .r12 ∧
      reg z .r13=reg s .r13 ∧ reg z .r14=reg s .r14 := by
    have g3 := (val 3 (by decide) (by decide)).trans bx
    have g5 := (val 5 (by decide) (by decide)).trans bp
    have g12 := (val 12 (by decide) (by decide)).trans r12
    have g13 := (val 13 (by decide) (by decide)).trans r13
    have g14 := (val 14 (by decide) (by decide)).trans r14
    simp only [word,argsOf_get] at g3 g5 g12 g13 g14
    exact ⟨g3,g5,g12,g13,g14⟩
  have main : MainLocals l H z base := ⟨localMem,regs.2.2.1.trans before.1.steps,
    regs.2.2.2.1.trans before.1.seed,regs.2.2.2.2.trans before.1.options,regs.1.trans before.1.transformer⟩
  obtain ⟨t,obj,vocab⟩ := before.1.words
  have object : reg z .rbp=base+368 := regs.2.1.trans before.1.tokenizer
  have tokens := tokenObjectsAfterFrame obj vocab object main.heap.inv (fun _ h => h)
    (allocsAfterStores before.1.toMainLocalsMem fr writes) (fr.readable vocab.read)
    (objectWordAfterStores before.1.toMainLocalsMem fr writes)
  have compute := transformerComputeAfterStores before.1.toMainLocalsMem before.1.compute fr writes
  have fields : SamplerFields z.external base := mem ▸ samplerFieldsStored before.1.toMainLocalsMem
  constructor
  · change Tokenized l H z (reg z .rsp+8) ∧ SamplerFields z.external (reg z .rsp+8)
    rw [atBase]
    exact ⟨⟨main,object,transformerAfterStores before.1.toMainLocalsMem before.1.built fr writes main.transformer,
      ⟨t,tokens⟩,fr.space ▸ before.1.zero,mxcsr,compute⟩,fields⟩
  · have load : memLoad z.external (reg z .rsp) 64=0x401240 := by rw [stack,←current.store]; exact ret
    have rd : Readable z.external (reg z .rsp) 8 := sp ▸ fr.readable before.1.mode.retRead
    have lim : (reg z .rsp).toNat+8≤AddressSpace.userAddressLimit := by
      have addr : base-8=(base+968)-976 := by bv_normalize
      have pos := main.heap.window.at_ (by decide : 976≤32712)
      have top := main.top
      rw [sp,addr]
      change ((base+968)-976).toNat=(base+968).toNat-976 at pos
      omega
    have sz := (val 7 (by decide) (by decide)).trans args.bytes
    refine ⟨wordOfLoad (s:=z) rd (by decide) lim load,?_⟩
    simpa only [word,argsOf_get] using! sz

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
