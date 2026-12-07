import ProvableZdr.Llama2c.Main.LegPlans.Builders
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 14000

def samplerMem (sp : BitVec 64) (m : KernelData) :=
  memStore (memStore (memStore (memStore m (sp+72) (1 : BitVec 64)) (sp+64) packedOptions)
    (sp+48) (32000 : BitVec 32)) (sp-8) Site.sampler.pc

structure SamplerArgs (v : Regs) (m : KernelData) (c : Call) : Prop where
  bytes : word c.args 7=256000
  stack : c.rsp=word v 4-8
  store : c.mem=samplerMem (word v 4) m
  saved : CalleeSavedKept v c.args
  df : c.args[22]=v[22]

/-- The inlined build_sampler charges eight bytes per vocabulary entry and
    initializes its three fields before it enters public malloc. -/
theorem samplerCall (v : Regs) (m : KernelData) (outer : Frames)
    (rd : Readable m (word v 4+100) 4) (vocab : memLoad m (word v 4+100) 32=32000)
    (pair : word v 14=packedOptions) (seed : word v 13=1)
    (writes : ∀ k∈[72,64,48], Writable Img.image.code m (word v 4+BitVec.ofNat 64 k) (if k=48 then 4 else 8))
    (slot : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, SamplerArgs v m c ∧ Entered .sampler (bodyAt 20 (b20 Img.place_main) v m outer) c outer 6 := by
  let sp := word v 4
  let m1 := memStore m (sp+72) (1 : BitVec 64)
  let m2 := memStore m1 (sp+64) packedOptions
  let m3 := memStore m2 (sp+48) (32000 : BitVec 32)
  have w72 : Writable Img.image.code m (sp+72) 8 := writes 72 (by decide)
  have w64 : Writable Img.image.code m1 (sp+64) 8 := (KeptBytes.store m (sp+72) (1 : BitVec 64)).writable (writes 64 (by decide))
  have w48 : Writable Img.image.code m2 (sp+48) 4 := (KeptBytes.store m1 (sp+64) packedOptions).writable
    ((KeptBytes.store m (sp+72) (1 : BitVec 64)).writable (writes 48 (by decide)))
  have wr : Writable Img.image.code m3 (sp-8) 8 := (KeptBytes.store m2 (sp+48) (32000 : BitVec 32)).writable
    ((KeptBytes.store m1 (sp+64) packedOptions).writable ((KeptBytes.store m (sp+72) (1 : BitVec 64)).writable slot))
  have pc : Img.place_main.pc code 96=Site.sampler.pc := by decide +kernel
  obtain ⟨w,step,args⟩ : ∃ w : Regs,
      (bodyAt 20 (b20 Img.place_main) v m outer).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image "malloc" w (samplerMem sp m) (Site.sampler.frames outer)) ∧
      SamplerArgs v m ⟨w,samplerMem sp m⟩ := by
    unfold word at rd vocab seed pair
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b20_eval]; dsimp only
    erw [ite_eq_left rd,vocab,seed,pair,ite_eq_left w72,ite_eq_left w64,ite_eq_left w48,ite_eq_left wr,pc,Thread.transfer_call_fn]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩⟩
  refine ⟨_,args,Entered.ofBlock step (by decide) ?_⟩
  unfold Call.ret; rw [args.stack]
  exact memLoad_memStore_kernel Img.image.code m3 _ (by decide) (by decide) _ wr

end ProvableZdr.Llama2c.Main.LegPlans
