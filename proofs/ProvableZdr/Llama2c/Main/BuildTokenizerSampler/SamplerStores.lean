import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenObjects
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Slots
import ProvableZdr.Llama2c.Main.LegPlans.Sampler

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- Values after the machine stores at main block 20, including the return
push. The three fields are read through the same selected store as malloc. -/
theorem samplerFieldsStored {l H s base} (loc : MainLocalsMem l H s base) :
    SamplerFields (LegPlans.samplerMem base s.external) base := by
  let p := base-8
  have addr : p=(base+968)-976 := by dsimp [p]; bv_normalize
  have w := loc.heap.window
  have region : Musl.Fmt.Region s.external p 88 := by
    refine ⟨addr ▸ w.readAt (by decide : 976≤32712) (by decide),
      addr ▸ w.writeAt (by decide : 976≤32712) (by decide),?_⟩
    exact fun x y _ _ => w.injective x y trivial trivial
  have a : base+72=p+BitVec.ofNat 64 80 := by dsimp [p]; bv_normalize
  have b : base+64=p+BitVec.ofNat 64 72 := by dsimp [p]; bv_normalize
  have c : base+48=p+BitVec.ofNat 64 56 := by dsimp [p]; bv_normalize
  let m1 := memStore s.external (p+BitVec.ofNat 64 80) (1#64)
  let m2 := memStore m1 (p+BitVec.ofNat 64 72) LegPlans.packedOptions
  let m3 := memStore m2 (p+BitVec.ofNat 64 56) (32000#32)
  have r1 : Musl.Fmt.Region m1 p 88 := region.store ..
  have r2 : Musl.Fmt.Region m2 p 88 := r1.store ..
  have r3 : Musl.Fmt.Region m3 p 88 := r2.store ..
  have endMem : LegPlans.samplerMem base s.external=memStore m3 (p+BitVec.ofNat 64 0) LegPlans.Site.sampler.pc := by
    unfold LegPlans.samplerMem m3 m2 m1
    rw [a,b,c,show p+BitVec.ofNat 64 0=p from BitVec.add_zero p]
    rfl
  rw [endMem]
  constructor
  · rw [c,r3.load_store_apart 56 0 (r:=32) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r2.load_store_self 56 (by decide) (by decide) (by decide) (by decide) _
  · rw [b,r3.load_store_apart 72 0 (r:=64) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    change memLoad (memStore m2 _ (32000#32)) _ 64 = _
    rw [r2.load_store_apart 72 56 (r:=64) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r1.load_store_self 72 (by decide) (by decide) (by decide) (by decide) LegPlans.packedOptions
  · rw [a,r3.load_store_apart 80 0 (r:=64) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    change memLoad (memStore m2 _ (32000#32)) _ 64 = _
    rw [r2.load_store_apart 80 56 (r:=64) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    change memLoad (memStore m1 _ LegPlans.packedOptions) _ 64 = _
    rw [r1.load_store_apart 80 72 (r:=64) _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact region.load_store_self 80 (by decide) (by decide) (by decide) (by decide) (1#64)

theorem samplerWriteSet (base : Ptr) (m : KernelData) :
    ∃ W, KeptBytes m (LegPlans.samplerMem base m) W ∧ ∀ r∈W, MainStore base r := by
  refine ⟨_,(((KeptBytes.store m (base+72) (1#64)).trans (KeptBytes.store _ (base+64) LegPlans.packedOptions)).trans
    (KeptBytes.store _ (base+48) (32000#32))).trans (KeptBytes.store _ (base-8) LegPlans.Site.sampler.pc),?_⟩
  intro r hr
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact .inr ⟨72,by decide,by change 72+8≤80; decide,rfl⟩
  · exact .inr ⟨64,by decide,by change 64+8≤80; decide,rfl⟩
  · exact .inr ⟨48,by decide,by change 48+4≤80; decide,rfl⟩
  · exact .inl rfl

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
