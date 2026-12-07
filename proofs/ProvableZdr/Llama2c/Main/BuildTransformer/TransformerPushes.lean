import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerEnter

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c Concrete Llama2c.Main

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

/-- Read back the three hardware pushes in main's stack window. The earlier
    return address and saved RBX survive the later, disjoint stores. -/
theorem stackLoads {l ds H s c} (slot : ParsedSlot l ds H s)
    (args : LegPlans.Arguments .transformer (argsOf (ThreadContext.capture s)) s.external c) :
    let base := reg s .rsp
    let m := Calls.Transformer.pushed c
    memLoad m (base-8) 64 = 0x4011f7 ∧ memLoad m (base-16) 64 = base+80 ∧
      memLoad m (base-24) 64 = 0x4021c8 := by
  let base := reg s .rsp
  let v := argsOf (ThreadContext.capture s)
  let win := slot.heap.window
  let at_ (k : Nat) := base+968-BitVec.ofNat 64 k
  have rsp : word v 4=base := argsOf_get64 _ 4 (by decide)
  have b : LegPlans.BuilderArgs v s.external LegPlans.Site.transformer.pc (word v 4+80)
      (memLoad s.external (word v 4+40) 64) (word v 4+80) (word v 5) LegPlans.packedOptions c := args
  let m₁ := memStore s.external (at_ 976) (0x4011f7 : BitVec 64)
  let m₂ := memStore m₁ (at_ 984) (base+80)
  let m₃ := memStore m₂ (at_ 992) (0x4021c8 : BitVec 64)
  have stack : c.rsp=base-8 := by rw [b.stack,rsp]
  have one : base-8=at_ 976 := by dsimp [at_]; bv_normalize
  have two : base-16=at_ 984 := by dsimp [at_]; bv_normalize
  have three : base-24=at_ 992 := by dsimp [at_]; bv_normalize
  have pushed : Calls.Transformer.pushed c = m₃ := by
    unfold Calls.Transformer.pushed
    rw [b.store, b.transformer, stack, rsp, one]
    change memStore (memStore m₁ (at_ 976-8) (base+80)) (at_ 976-16) _ = m₃
    rw [show at_ 976-8=at_ 984 by dsimp [at_]; bv_normalize,
      show at_ 976-16=at_ 992 by dsimp [at_]; bv_normalize]
  have write {m : KernelData} (space : Memory.space m=Memory.space s.external)
      (k : Nat) (small : k≤32712) (inside : 8≤k) (value : BitVec 64) :
      memLoad (memStore m (at_ k) value) (at_ k) 64=value :=
    memLoad_memStore_kernel Img.code m (at_ k) (by decide) (by decide) value ((win.of_space space).writeAt small inside)
  have keep {m : KernelData} (space : Memory.space m=Memory.space s.external)
      (i j : Nat) (hi : i≤32712) (hj : j≤32712) (apart : i+8≤j) (value : BitVec 64) :
      memLoad (memStore m (at_ j) value) (at_ i) 64 = memLoad m (at_ i) 64 :=
    memLoad_memStore_apart_kernel m value ((win.of_space space).readAt (n:=8) hi (by omega)).1
      ((win.of_space space).apartAt hi hj (by omega) (by omega) (.inr apart))
  have s₁ : Memory.space m₁ = Memory.space s.external := space_memStore ..
  have s₂ : Memory.space m₂ = Memory.space s.external := (space_memStore ..).trans s₁
  change memLoad (Calls.Transformer.pushed c) (base-8) 64 = _ ∧ _
  rw [pushed,one,two,three]
  exact ⟨(keep s₂ 976 992 (by decide) (by decide) (by decide) _).trans
      ((keep s₁ 976 984 (by decide) (by decide) (by decide) _).trans (write rfl 976 (by decide) (by decide) _)),
    (keep s₂ 984 992 (by decide) (by decide) (by decide) _).trans (write s₁ 984 (by decide) (by decide) _),
    write s₂ 992 (by decide) (by decide) _⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
