import ProvableZdr.Llama2c.Img.Evals346
import ProvableZdr.Llama2c.Img.Evals347
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step

/-! # `memcpy` of at most one byte

`string_read` copies `min(k, 1)` bytes. The registry's `memcpySpec` needs
`AllInjective` of the whole memory; this local contract needs only the two
bytes and the return slot, and states DF kept. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

set_option maxRecDepth 8192 in
theorem lookupMemcpy : image.func "memcpy" = some (Fn.memcpy.ir place_memcpy) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.memcpy.fn, place_memcpy⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memcpy")) rfl

def memcpy1Spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ (word v 2 = 0 ∨ word v 2 = 1) ∧ v[22].get 1 = 0 ∧
    (word v 2 = 1 → Readable m (word v 6) 1 ∧ Writable code m (word v 7) 1 ∧ Apart m c.rsp 8 (word v 7) 1)
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    KeptBytes c.mem o.store [(word c.args 7, (word c.args 2).toNat)] ∧
    (word c.args 2 = 1 → memLoad o.store (word c.args 7) 8 = memLoad c.mem (word c.args 6) 8)

theorem memcpy1_within : SatisfiesWithin image "memcpy" memcpy1Spec (fun _ => 12) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, len, df, acc⟩
  change Call at c
  have entry : Thread.enterFn image "memcpy" c.args c.mem [] =
      some ⟨"memcpy", 0, 0, ⟨c.args, Fn.memcpy.b0 place_memcpy, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupMemcpy]; rfl
  have g4 : Value.get 64 c.args[4] = c.rsp := rfl
  have gdf : Value.get 1 c.args[22] = 0 := df
  have r1 : Readable c.mem c.rsp 8 := ret.1
  have r2 : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit := ret.2
  rcases len with h0 | h1
  · have g2 : Value.get 64 c.args[2] = 0 := h0
    apply Exists.intro; apply Exists.intro
    refine ⟨entry, ?run, ?post⟩
    case run =>
      apply ExecWithin.mono
      apply ExecWithin.stepK lookupMemcpy 3
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b0_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 2
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b3_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 1
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b4_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 2
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b5_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.doneK lookupMemcpy 1
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b7_eval]
        scan_simp [g4, r1, r2]
        rfl
      all_goals first | decide | (dsimp only; omega)
    case post =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · exact KeptBytes.refl _ _
      · intro h; rw [h0] at h; cases h
  · have g2 : Value.get 64 c.args[2] = 1 := h1
    obtain ⟨rs, wd, ap⟩ := acc h1
    have rs' : Readable c.mem (Value.get 64 c.args[6]) 1 := rs
    have wd' : Writable code c.mem (Value.get 64 c.args[7]) 1 := wd
    have rdS : ∀ v : BitVec 8, Readable (memStore c.mem (Value.get 64 c.args[7]) v) c.rsp 8 :=
      fun v => r1.memStore _ _
    have ldS : ∀ v : BitVec 8, memLoad (memStore c.mem (Value.get 64 c.args[7]) v) c.rsp 64 =
        memLoad c.mem c.rsp 64 := fun v => load_store_apart' v r1 ap
    apply Exists.intro; apply Exists.intro
    refine ⟨entry, ?run, ?post⟩
    case run =>
      apply ExecWithin.mono
      apply ExecWithin.stepK lookupMemcpy 3
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b0_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 2
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b3_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 1
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b4_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 2
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b5_eval]
        scan_simp [g2, Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.stepK lookupMemcpy 3
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b6_eval]
        scan_simp [g2, gdf, rs', wd', Thread.enter_of_func lookupMemcpy, Fn.memcpy.ir]
        rfl
      apply ExecWithin.doneK lookupMemcpy 1
      · rw [Thread.blockStep_enter lookupMemcpy, Fn.memcpy.b7_eval]
        scan_simp [g4, rdS, ldS, r2]
        rfl
      all_goals first | decide | (dsimp only; omega)
    case post =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · have e : (word c.args 2).toNat = 8 / 8 := by rw [h1]; rfl
        rw [e]; exact KeptBytes.store _ _ _
      · intro _
        exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wd

end ProvableZdr.Llama2c.Musl.Fmt.Scan
