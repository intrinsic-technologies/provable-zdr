import ProvableZdr.Llama2c.Img.Evals416
import ProvableZdr.Llama2c.Img.Evals417
import ProvableZdr.Llama2c.Musl.Libm.Blocks

namespace ProvableZdr.Llama2c.Musl.Libm.Scalbn
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.scalbn
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxRecDepth 8000

/-- The two RIP-relative doubles in the positive and negative exponent branches. -/
def Reads (π : Placement) (m : KernelData) : Prop :=
  Readable m (π.pc code 2 + 8 + (π.rel32 code 0).signExtend 64) 8 ∧
  Readable m (π.pc code 20 + 8 + (π.rel32 code 1).signExtend 64) 8

def spec (π : Placement) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ MxcsrMasked v ∧ Reads π m
  post c o := c.Returns o ∧ o.store = c.mem ∧ MxcsrMasked o.values

private structure Ready (π : Placement) (c : Call) (v : Regs) : Prop where
  ret : c.Returnable
  masks : MxcsrMasked c.args
  reads : Reads π c.mem
  keep : Keep c.args v

private theorem Ready.mask {π c v} (h : Ready π c v) :
    (Value.get 32 v[39]).extractLsb' 7 6 = 63 :=
  MxcsrMasked.of_saved h.keep.2.2.2.2.2.2.2 h.masks

private theorem Ready.next {π c v w} (h : Ready π c v) (pres : Keep v w) : Ready π c w :=
  ⟨h.ret, h.masks, h.reads, h.keep.trans pres⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "scalbn" = some (ir π))

private abbrev FrameAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Ready π c v → Blocks.Run img ((spec π).post c) n ⟨"scalbn", b, 0, ⟨v, body, c.mem⟩, []⟩

local macro "keep_regs" : tactic => `(tactic|
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by first | rfl | exact savedControls_mxOr rfl rfl⟩)

private theorem finished {c : Call} {o : CFG.Output Value KernelData Reg.count} {v : Regs}
    (h : Ready π c v) (ret : c.Returns o ∧ o.store = c.mem) :
    c.Returns o ∧ o.store = c.mem ∧ MxcsrMasked o.values :=
  ⟨ret.1, ret.2, ret.1.2.2.masked h.masks⟩

include lookup

private theorem at5 : FrameAt (π := π) (img := img) 5 (b5 π) 10 := by
  intro c v h
  apply Blocks.block lookup (b := 5) (k := 10) (n := 0) (by decide : max 1 (counts 5).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b5_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  have ret : Readable c.mem (Value.get 64 v[4]) 8 ∧
      (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by
    rw [h.keep.2.1]; exact h.ret
  rw [ite_eq_left ret, Thread.transfer_returned, Thread.ret_nil]
  apply finished h
  exact leaf_returns h.keep rfl rfl (Value.get_mk64 _) rfl rfl rfl rfl rfl rfl (savedControls_mxOr rfl rfl)

private theorem at4 : FrameAt (π := π) (img := img) 4 (b4 π) 20 := by
  intro c v h
  apply Blocks.block lookup (b := 4) (k := 10) (n := 10) (by decide : max 1 (counts 4).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b4_eval]
  try extract_lets
  apply Blocks.go lookup (body := b5 π) rfl
  refine at5 lookup c _ (h.next ?_)
  keep_regs

private theorem at8 : FrameAt (π := π) (img := img) 8 (b8 π) 30 := by
  intro c v h
  apply Blocks.block lookup (b := 8) (k := 10) (n := 20) (by decide : max 1 (counts 8).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b8_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.go lookup (body := b4 π) rfl
  refine at4 lookup c _ (h.next ?_)
  keep_regs

private theorem at7 : FrameAt (π := π) (img := img) 7 (b7 π) 20 := by
  intro c v h
  apply Blocks.block lookup (b := 7) (k := 10) (n := 10) (by decide : max 1 (counts 7).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b7_eval]
  try extract_lets
  apply Blocks.go lookup (body := b5 π) rfl
  refine at5 lookup c _ (h.next ?_)
  keep_regs

private theorem at6 : FrameAt (π := π) (img := img) 6 (b6 π) 40 := by
  intro c v h
  apply Blocks.block lookup (b := 6) (k := 10) (n := 30) (by decide : max 1 (counts 6).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b6_eval]
  try extract_lets
  simp only [h.mask, h.reads.2, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b8 π) rfl
    refine at8 lookup c _ (h.next ?_)
    keep_regs
  · apply Blocks.go lookup (body := b7 π) rfl
    apply Blocks.Run.mono (n := 20) (bound := by decide)
    refine at7 lookup c _ (h.next ?_)
    keep_regs

private theorem at3 : FrameAt (π := π) (img := img) 3 (b3 π) 50 := by
  intro c v h
  apply Blocks.block lookup (b := 3) (k := 10) (n := 40) (by decide : max 1 (counts 3).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b3_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go lookup (body := b6 π) rfl
    refine at6 lookup c _ (h.next ?_)
    keep_regs
  · apply Blocks.go lookup (body := b4 π) rfl
    apply Blocks.Run.mono (n := 20) (bound := by decide)
    refine at4 lookup c _ (h.next ?_)
    keep_regs

private theorem at2 : FrameAt (π := π) (img := img) 2 (b2 π) 20 := by
  intro c v h
  apply Blocks.block lookup (b := 2) (k := 10) (n := 10) (by decide : max 1 (counts 2).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b2_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.go lookup (body := b5 π) rfl
  refine at5 lookup c _ (h.next ?_)
  keep_regs

private theorem at1 : FrameAt (π := π) (img := img) 1 (b1 π) 30 := by
  intro c v h
  apply Blocks.block lookup (b := 1) (k := 10) (n := 20) (by decide : max 1 (counts 1).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b1_eval]
  try extract_lets
  simp only [h.mask, h.reads.1, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b5 π) rfl
    apply Blocks.Run.mono (n := 10) (bound := by decide)
    refine at5 lookup c _ (h.next ?_)
    keep_regs
  · apply Blocks.go lookup (body := b2 π) rfl
    refine at2 lookup c _ (h.next ?_)
    keep_regs

private theorem at0 : FrameAt (π := π) (img := img) 0 (b0 π) 60 := by
  intro c v h
  apply Blocks.block lookup (b := 0) (k := 10) (n := 50) (by decide : max 1 (counts 0).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b0_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go lookup (body := b3 π) rfl
    refine at3 lookup c _ (h.next ?_)
    keep_regs
  · apply Blocks.go lookup (body := b1 π) rfl
    apply Blocks.Run.mono (n := 30) (bound := by decide)
    refine at1 lookup c _ (h.next ?_)
    keep_regs

theorem within : SatisfiesWithin img "scalbn" (spec π) (fun _ => 60) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩, ret, masks, reads⟩
  obtain ⟨o, run, post⟩ := at0 lookup c c.args ⟨ret, masks, reads, Keep.refl _⟩
  refine ⟨_, o, ?_, run, post⟩
  rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.Scalbn
