import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.BuilderExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerEndpoint
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

noncomputable abbrev samplerSource (g : KernelState) : Thread KernelData :=
  LegPlans.bodyAt 20 (Img.Fn.main.b20 Img.place_main) (argsOf (Machine.ThreadContext.capture g)) g.external []

noncomputable abbrev samplerTarget (c : Call) : Thread KernelData :=
  ⟨"malloc",0,0,⟨c.args,Img.Fn.malloc.b0 Img.place_malloc,c.mem⟩,LegPlans.Site.sampler.frames []⟩

private theorem localOffset (base : BitVec 64) (k : Nat) (hi : k≤968) :
    base+BitVec.ofNat 64 k=(base+968)-BitVec.ofNat 64 (968-k) := by
  rw [←BitVec.ofNat_sub_ofNat_of_le 968 k (by omega) hi]
  bv_omega

/-- At each retimed source the released sampler executes precisely six
instructions. All inputs come from the tokenizer return on that store. -/
theorem samplerProgram {l H g} (before : Tokenized l H g (reg g .rsp))
    (vocab : Composition.Word g (reg g .rsp+100) 4 32000) :
    ∃ c, LegPlans.SamplerArgs (argsOf (Machine.ThreadContext.capture g)) g.external c ∧
      c.ret=0x401240 ∧ StepsN Img.image 6 (samplerSource g) (samplerTarget c) := by
  let v := argsOf (Machine.ThreadContext.capture g)
  let base := reg g .rsp
  have sp : word v 4=base := by simp only [v,word,argsOf_get]; rfl
  have r13 : word v 13=reg g .r13 := by simp only [v,word,argsOf_get]; rfl
  have r14 : word v 14=reg g .r14 := by simp only [v,word,argsOf_get]; rfl
  have win := before.heap.window
  have off : base+100=(base+968)-868 := localOffset base 100 (by decide)
  have read : Readable g.external (base+100) 4 := off ▸ win.readAt (by decide : 868≤32712) (by decide)
  have cap : (base+100).toNat+4≤AddressSpace.userAddressLimit := by
    have addr := win.at_ (by decide : 868≤32712)
    change ((base+968)-868).toNat=(base+968).toNat-868 at addr
    rw [off,addr]
    have top := before.top
    dsimp only [base] at *
    omega
  have loaded : memLoad g.external (base+100) 32=32000 := loadOfWord read (by decide) cap vocab (by decide)
  have write (k : Nat) (hk : k∈([72,64,48] : List Nat)) :
      Writable Img.code g.external (base+BitVec.ofNat 64 k) (if k=48 then 4 else 8) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> rw [localOffset _ _ (by decide)] <;> apply win.writeAt <;> decide
  obtain ⟨c,args,entered⟩ := LegPlans.samplerCall v g.external [] (sp ▸ read) (sp ▸ loaded)
    (r14.trans before.options) (r13.trans before.seed) (sp ▸ write) (sp ▸ before.mode.retWrite)
  have atMalloc : Thread.enterFn Img.image LegPlans.Site.sampler.name c.args c.mem (LegPlans.Site.sampler.frames [])=some (samplerTarget c) := by
    have fn : Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) := rfl
    change Thread.enterFn Img.image "malloc" _ _ _=_
    rw [Thread.enterFn_of_func fn,Thread.enter_of_func fn]; rfl
  obtain ⟨j,le,path⟩ := entered.path _ atMalloc
  have six : j=6 := by
    by_cases same : j=6
    · exact same
    have inner := localInsideBlock path Main.lookup (by change 0+j<6; omega)
      (builderBlocksLocal _ _).2.2.2
    have bad : "malloc"="main" := inner.1
    exact (by decide : "malloc" ≠ "main") bad |>.elim
  exact ⟨c,args,entered.returnWord,six ▸ path⟩

theorem samplerBoundedPrefix {g n u} (path : StepsN Img.image n (samplerSource g) u) (lt : n<6) :
    u.fn="main" ∧ ExpiryLocal Img.code u.cursor.body :=
  let inner := localInsideBlock path Main.lookup (by change 0+n<6; omega) (builderBlocksLocal _ _).2.2.2
  ⟨inner.1,inner.2.2.2⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
