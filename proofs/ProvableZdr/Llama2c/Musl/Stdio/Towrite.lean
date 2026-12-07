import ProvableZdr.Llama2c.Img.Evals433
import ProvableZdr.Llama2c.Img.Evals434
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace Musl.Stdio.Towrite

set_option maxRecDepth 8192 in
private theorem lookup___towrite : image.func "__towrite" = some (Fn.__towrite.ir place___towrite) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__towrite.fn, place___towrite⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__towrite")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"__towrite", b, 0, ⟨v, body place___towrite, m⟩, []⟩

def markMode (k : KernelData) (p : BitVec 64) : KernelData :=
  let mode := memLoad k (p + 136) 32
  memStore k (p + 136) ((mode - 1) ||| mode)

def denied (flags : BitVec 32) := (flags.setWidth 8 &&& 8) != 0

/-- Little-endian pair of the end and current output pointers stored by movups. -/
def writePair (last pos : BitVec 64) :=
  punpcklSpec 64 (movdSpec 64 128 last) (movdSpec 64 128 pos)

def asWriter (k : KernelData) (p : BitVec 64) : KernelData :=
  let buf := memLoad k (p + 88) 64
  let size := memLoad k (p + 96) 64
  let m := memStore k (p + 8) (0 : BitVec 128)
  memStore (memStore m (p + 56) buf) (p + 32) (writePair (size + buf) buf)

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v k := c.Holds v k ∧ c.Returnable ∧ FileAccess k (word v 7) ∧
    Apart k c.rsp 8 (word v 7) 232
  post c o := c.Returns o ∧
    let p := word c.args 7
    let flags := memLoad c.mem p 32
    let marked := markMode c.mem p
    if denied flags then
      o.store = memStore marked p (flags ||| 32) ∧ word o.values 0 = 0xffffffff
    else o.store = asWriter marked p ∧ word o.values 0 = 0

def directionSpec : FnSpec KernelData where
  Ctx := Call
  pre := spec.pre
  post c o := spec.post c o ∧ o.values[22]=c.args[22]

set_option maxRecDepth 4096 in
/-- Includes both valid output streams and attempts to write a read-only FILE. -/
theorem withinDirection : SatisfiesWithin image "__towrite" directionSpec (fun _ => 19) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, access, apart⟩
  change Call at c
  let p := word c.args 7
  let flags := memLoad c.mem p 32
  let mode := memLoad c.mem (p + 136) 32
  let marked := markMode c.mem p
  have modeVal (x : BitVec 32) : ((x.setWidth 64 - 1).setWidth 32 ||| x) = ((x - 1) ||| x) := by
    congr 1; bv_omega
  have k₁ := KeptBytes.store c.mem (p + 136) ((mode - 1) ||| mode)
  have kept₁ : KeptBytes c.mem marked [(p, 232)] :=
    access.storeField (KeptBytes.refl _ _) 136 32 _ (by decide) (by decide)
  have rm := access.readAt 136 4 (by decide) (by decide)
  have wm := access.writeAt 136 4 (by decide) (by decide)
  have rf₀ : Readable c.mem p 4 := by simpa using access.readAt 0 4 (by decide) (by decide)
  have rf := k₁.readable rf₀
  have sameFlag : memLoad marked p 32 = flags := by
    apply k₁.load rf₀.1
    intro w hw
    rw [List.mem_singleton] at hw
    subst w
    simpa [p] using access.apartAt 0 4 136 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have entry : Thread.enterFn image "__towrite" c.args c.mem [] = some (block 0 Fn.__towrite.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup___towrite]; rfl
  have start : ∃ v, (block 0 Fn.__towrite.b0 c.args c.mem).blockStep image =
      .next (if denied flags then block 2 Fn.__towrite.b2 v marked else block 1 Fn.__towrite.b1 v marked) ∧
      Keep c.args v ∧ word v 7 = p ∧ word v 0 = flags.setWidth 64 ∧ v[22]=c.args[22] := by
    rw [Thread.blockStep_enter lookup___towrite, Fn.__towrite.b0_eval]
    dsimp only
    have pk : Value.get 64 c.args[7] = p := rfl
    simp only [pk, modeVal, image_code]
    change Readable c.mem (p + 136) 4 at rm
    change Writable code c.mem (p + 136) 4 at wm
    change Readable marked p 4 at rf
    rw [ite_eq_left rm, ite_eq_left wm]
    have mEq : memStore c.mem (p + 136) (((memLoad c.mem (p + 136) 32) - 1) ||| memLoad c.mem (p + 136) 32) = marked := rfl
    simp only [mEq, rf, ↓reduceIte, sameFlag]
    simp only [testFlags, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases h : denied flags = true
    all_goals
      refine ⟨?_, ?step, ?_⟩
      case step =>
        first
        | rw [ite_eq_left (show (flags.setWidth 8 &&& 8) ≠ 0 from by simpa [denied] using h), ite_eq_left h]
        | rw [ite_eq_right (show ¬ (flags.setWidth 8 &&& 8) ≠ 0 from by simpa [denied] using h), ite_eq_right h]
        simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___towrite, Fn.__towrite.ir,
          Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        rfl
      exact ⟨Keep.refl _, rfl, rfl, rfl⟩
  obtain ⟨v, step, keep, arg, val, df⟩ := start
  have rsp : Value.get 64 v[4] = c.rsp := congrArg (Value.get 64) keep.2.1
  have saved : CalleeSavedKept c.args v :=
    ⟨congrArg (Value.get 64) keep.1, congrArg (Value.get 64) keep.2.2.1,
     congrArg (Value.get 64) keep.2.2.2.1, congrArg (Value.get 64) keep.2.2.2.2.1,
     congrArg (Value.get 64) keep.2.2.2.2.2.1, congrArg (Value.get 64) keep.2.2.2.2.2.2.1, keep.2.2.2.2.2.2.2⟩
  unfold word at arg val
  by_cases h : denied flags = true
  · rw [ite_eq_left h] at step
    have k₂ := access.storeField kept₁ 0 32 (flags ||| 32) (by decide) (by decide)
    have k₂' : KeptBytes c.mem (memStore marked p (flags ||| 32)) [(p, 232)] := by simpa using k₂
    obtain ⟨rr, sr⟩ := returnSlot_kept ret apart k₂'
    have wf : Writable code marked p 4 := kept₁.writable (by simpa [p] using access.writeAt 0 4 (by decide) (by decide))
    have low : (memLoad (memStore marked p (flags ||| 32)) c.rsp 64).toNat < Memory.userLimit := by rw [sr]; exact ret.2
    refine ⟨_, ?_, entry, (ExecWithin.step lookup___towrite (N := 7) (by decide) (by decide) step
      (ExecWithin.doneAt lookup___towrite ?stop (by decide : (Fn.__towrite.counts 2).length ≤ 4))).mono
      (by decide : 7 + 4 ≤ 19), ?_⟩
    case stop =>
      rw [Thread.blockStep_enter lookup___towrite, Fn.__towrite.b2_eval]
      simp only [arg, val, rsp, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      erw [ite_eq_left wf, ite_eq_left ⟨rr, low⟩,
        sr, Thread.transfer_returned, Thread.ret_nil]
    refine ⟨⟨⟨rfl, rfl, saved⟩, ?_⟩, df⟩
    erw [ite_eq_left h]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h] at step
    let buf := memLoad marked (p + 88) 64
    let size := memLoad marked (p + 96) 64
    let m₂ := memStore marked (p + 8) (0 : BitVec 128)
    let m₃ := memStore m₂ (p + 56) buf
    have k₂ := access.storeField kept₁ 8 128 0 (by decide) (by decide)
    have k₃ := access.storeField k₂ 56 64 buf (by decide) (by decide)
    have k₄ := access.storeField k₃ 32 128 (writePair (size + buf) buf) (by decide) (by decide)
    obtain ⟨rr, sr⟩ := returnSlot_kept ret apart k₄
    change memLoad (asWriter marked p) c.rsp 64 = c.ret at sr
    change Readable (asWriter marked p) c.rsp 8 at rr
    have low : (memLoad (asWriter marked p) c.rsp 64).toNat < Memory.userLimit := by rw [sr]; exact ret.2
    have rBuf := kept₁.readable (access.readAt 88 8 (by decide) (by decide))
    have rSize := kept₁.readable (access.readAt 96 8 (by decide) (by decide))
    have wRead := kept₁.writable (access.writeAt 8 16 (by decide) (by decide))
    have wBase := k₂.writable (access.writeAt 56 8 (by decide) (by decide))
    have wPair := k₃.writable (access.writeAt 32 16 (by decide) (by decide))
    refine ⟨_, ?_, entry, ExecWithin.step lookup___towrite (N := 7) (by decide) (by decide) step
      (ExecWithin.doneAt lookup___towrite ?stop (by decide : (Fn.__towrite.counts 1).length ≤ 12)), ?_⟩
    case stop =>
      rw [Thread.blockStep_enter lookup___towrite, Fn.__towrite.b1_eval]
      simp only [arg, rsp]
      erw [ite_eq_left rBuf, ite_eq_left rSize, ite_eq_left wRead, ite_eq_left wBase, ite_eq_left wPair,
        ite_eq_left ⟨rr, low⟩]
      rw [Thread.transfer_returned, Thread.ret_nil]
    refine ⟨⟨⟨congrArg (fun x => some (Value.mk 64 x)) sr, rfl, saved⟩, ?_⟩, df⟩
    erw [ite_eq_right h]; exact ⟨rfl, rfl⟩

theorem within : SatisfiesWithin image "__towrite" spec (fun _ => 19) := by
  intro c v m pre
  obtain ⟨t,o,entered,path,post,_⟩ := withinDirection c v m pre
  exact ⟨t,o,entered,path,post⟩

end Musl.Stdio.Towrite
end ProvableZdr.Llama2c
