import ProvableZdr.Llama2c.Img.Evals339
import ProvableZdr.Llama2c.Musl.Fn.CompareTokens

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace SortDispatch

set_option maxRecDepth 8192 in
private theorem lookup_wrapper_cmp : image.func "wrapper_cmp" = some (Fn.wrapper_cmp.ir place_wrapper_cmp) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.wrapper_cmp.fn, place_wrapper_cmp⟩)
    (i := entries.findIdx (fun e => e.fn.name == "wrapper_cmp")) rfl

set_option maxRecDepth 8192 in
private theorem lookup_qsort : image.func "qsort" = some (Fn.qsort.ir place_qsort) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.qsort.fn, place_qsort⟩)
    (i := entries.findIdx (fun e => e.fn.name == "qsort")) rfl

/-- The only qsort_r thunk argument used by encode points at compare_tokens. -/
def wrapperSpec : FnSpec KernelData where
  Ctx := Strcmp.Context
  pre c v m := CompareTokens.spec.pre c v m ∧ word v 2 = 0x401560
  post := CompareTokens.spec.post

theorem wrapper_within_df : SatisfiesWithin image "wrapper_cmp" (withDirection wrapperSpec (·.args))
    (fun c => 7 * c.prefixLen + 19) := by
  rintro c _ _ ⟨⟨⟨rfl, rfl⟩, ret, ra, rb, scan⟩, target⟩
  let t : Thread KernelData := ⟨"wrapper_cmp", 0, 0,
    ⟨c.args, Fn.wrapper_cmp.b0 place_wrapper_cmp, c.mem⟩, []⟩
  have entry : Thread.enterFn image "wrapper_cmp" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup_wrapper_cmp]; rfl
  have jump : ∃ v, t.blockStep image = .ofOption (Thread.enterFn image "compare_tokens" v c.mem []) ∧
      KeepDF c.args v ∧ word v 7 = word c.args 7 ∧ word v 6 = word c.args 6 := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup_wrapper_cmp, Fn.wrapper_cmp.b0_eval]
      have low : (Value.get 64 c.args[2]).toNat < Memory.userLimit := by
        change (word c.args 2).toNat < _
        rw [target]
        decide
      simp only [low, ↓reduceIte]
      unfold word at target
      rw [target]
      change Thread.transfer _ _ _ _ (.jump _) = _
      erw [Thread.transfer_jump_fn]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp (disch := decide) only [Keep, word, savedControls, Values.getElem_select,
      Fin.getElem_fin, Vector.getElem_push_lt]
    all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | rfl
  obtain ⟨v, jump, keep, va, vb⟩ := jump
  let d : Strcmp.Context := ⟨⟨v, c.mem⟩, c.prefixLen, c.result⟩
  obtain ⟨u, o, ent, ex, ⟨post, mem, result⟩, df⟩ := CompareTokens.within_df d v c.mem
    ⟨⟨rfl, rfl⟩, keep.kept.tail_returnable ret, va ▸ ra, vb ▸ rb, by rw [va, vb]; exact scan⟩
  rw [ent] at jump
  exact ⟨t, o, entry, (ExecWithin.step lookup_wrapper_cmp (N := 1) (by decide) (by decide)
    jump ex).mono (by change 1 + (7 * c.prefixLen + 18) ≤ 7 * c.prefixLen + 19; omega),
    ⟨keep.kept.tail_returns post, mem, result⟩, df.trans keep.df⟩

theorem wrapper_within : SatisfiesWithin image "wrapper_cmp" wrapperSpec
    (fun c => 7 * c.prefixLen + 19) := withoutDirection wrapper_within_df

set_option maxRecDepth 8192 in
/-- qsort(base,n,width,cmp) tail-calls __qsort_r(base,n,width,wrapper_cmp,cmp)
under the caller's stack, preserving RSP, the callee-saved registers and memory. -/
theorem qsort_dispatch_df (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ t u v', Thread.enterFn image "qsort" v m s = some t ∧
      Thread.enterFn image "__qsort_r" v' m s = some u ∧ StepsLe image 3 t u ∧
      Keep v v' ∧ v'[22]=v[22] ∧ word v' 7 = word v 7 ∧ word v' 6 = word v 6 ∧ word v' 2 = word v 2 ∧
      word v' 1 = 0x40c08c ∧ word v' 8 = word v 1 := by
  let t : Thread KernelData := ⟨"qsort", 0, 0, ⟨v, Fn.qsort.b0 place_qsort, m⟩, s⟩
  have entry : Thread.enterFn image "qsort" v m s = some t := by
    rw [Thread.enterFn_of_func lookup_qsort]; rfl
  have jump : ∃ v', t.blockStep image = .ofOption (Thread.enterFn image "__qsort_r" v' m s) ∧
      Keep v v' ∧ v'[22]=v[22] ∧ word v' 7 = word v 7 ∧ word v' 6 = word v 6 ∧ word v' 2 = word v 2 ∧
      word v' 1 = 0x40c08c ∧ word v' 8 = word v 1 := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup_qsort, Fn.qsort.b0_eval, Thread.transfer_jump_fn]
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨v', jump, args⟩ := jump
  have lookup : image.func "__qsort_r" = some (Fn.__qsort_r.ir place___qsort_r) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__qsort_r.fn, place___qsort_r⟩)
      (i := entries.findIdx (fun e => e.fn.name == "__qsort_r")) rfl
  let u : Thread KernelData := ⟨"__qsort_r", 0, 0, ⟨v', Fn.__qsort_r.b0 place___qsort_r, m⟩, s⟩
  have ent : Thread.enterFn image "__qsort_r" v' m s = some u := by
    rw [Thread.enterFn_of_func lookup]; rfl
  rw [ent] at jump
  exact ⟨t, u, v', entry, ent, StepsLe.blockAt lookup_qsort jump (by decide : max 1 (Fn.qsort.counts 0).length ≤ 3), args⟩

theorem qsort_dispatch (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ t u v', Thread.enterFn image "qsort" v m s = some t ∧
      Thread.enterFn image "__qsort_r" v' m s = some u ∧ StepsLe image 3 t u ∧
      Keep v v' ∧ word v' 7 = word v 7 ∧ word v' 6 = word v 6 ∧ word v' 2 = word v 2 ∧
      word v' 1 = 0x40c08c ∧ word v' 8 = word v 1 := by
  obtain ⟨t,u,w,entry,child,run,kept,_,args⟩ := qsort_dispatch_df v m s
  exact ⟨t,u,w,entry,child,run,kept,args⟩

end SortDispatch
end ProvableZdr.Llama2c
