import ProvableZdr.Llama2c.Musl.Libm.RemPio2f.Frame

namespace ProvableZdr.Llama2c.Musl.Libm.RemPio2f
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.__rem_pio2f

set_option maxRecDepth 10000

structure Reads (π : Placement) (m : KernelData) : Prop where
  ro0 : Readable m (π.pc code 19 + 8 + (π.rel32 code 0).signExtend 64) 8
  ro1 : Readable m (π.pc code 21 + 8 + (π.rel32 code 1).signExtend 64) 8
  ro2 : Readable m (π.pc code 23 + 8 + (π.rel32 code 2).signExtend 64) 8
  ro3 : Readable m (π.pc code 32 + 8 + (π.rel32 code 3).signExtend 64) 8
  ro4 : Readable m (π.pc code 35 + 8 + (π.rel32 code 4).signExtend 64) 8
  ro5 : Readable m (π.pc code 38 + 8 + (π.rel32 code 5).signExtend 64) 8
  ro6 : Readable m (π.pc code 40 + 8 + (π.rel32 code 6).signExtend 64) 8
  ro7 : Readable m (π.pc code 43 + 8 + (π.rel32 code 7).signExtend 64) 8
  ro8 : Readable m (π.pc code 46 + 8 + (π.rel32 code 8).signExtend 64) 8

structure Pre (cm : CodeMap) (π : Placement) (c : Call) : Prop extends MemoryPre cm c where
  smallArg : small c.args
  masks : MxcsrMasked c.args
  consts : Reads π c.mem

def post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ KeptBytes c.mem o.store (footprint c) ∧ MxcsrMasked o.values

def spec (cm : CodeMap) (π : Placement) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Pre cm π c
  post := post

private structure Ready (cm : CodeMap) (π : Placement) (c : Call) (v : Regs) : Prop extends Pre cm π c where
  stack : Value.get 64 v[4] = c.rsp - 40
  outReg : Value.get 64 v[3] = output c
  r12 : v[12] = c.args[12]
  r13 : v[13] = c.args[13]
  r14 : v[14] = c.args[14]
  r15 : v[15] = c.args[15]
  controls : savedControls v = savedControls c.args

private theorem Ready.next {code π c v w} (h : Ready code π c v) (k : Keep v w) : Ready code π c w := by
  obtain ⟨r3, r4, _, r12, r13, r14, r15, ctrl⟩ := k
  exact ⟨h.toPre, (congrArg (Value.get 64) r4).trans h.stack, (congrArg (Value.get 64) r3).trans h.outReg,
    r12.trans h.r12, r13.trans h.r13, r14.trans h.r14, r15.trans h.r15, ctrl.trans h.controls⟩

private theorem Ready.mask {code π c v} (h : Ready code π c v) :
    (Value.get 32 v[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved h.controls h.masks

variable {img : Image KernelData} {π : Placement} (lookup : img.func "__rem_pio2f" = some (ir π))

private abbrev FrameAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Ready img.code π c v → Blocks.Run img (post c) n ⟨"__rem_pio2f", b, 0, ⟨v, body, saved c⟩, []⟩

include lookup

private theorem at3 : FrameAt (π := π) (img := img) 3 (b3 π) 5 := by
  intro c v h
  apply Blocks.block lookup (b := 3) (k := 5) (n := 0) (by decide : max 1 (counts 3).length ≤ 5)
  rw [Thread.blockStep_enter lookup, b3_eval]
  have bx : Value.get 64 v[4] + 24 = bxSlot c := by rw [h.stack]; unfold bxSlot; bv_omega
  have bp : Value.get 64 v[4] + 32 = bpSlot c := by rw [h.stack]; unfold bpSlot; bv_omega
  have ra : Value.get 64 v[4] + 40 = c.rsp := by rw [h.stack]; bv_omega
  have sp : Value.get 64 v[4] + 48 = c.rsp + 8 := by rw [h.stack]; bv_omega
  have write := (savedFrame c).writable h.outWrite
  have rb (x : BitVec 64) := (wroteFrame c x).readable h.bxRead
  have rp (x : BitVec 64) := (wroteFrame c x).readable h.bpRead
  have rr (x : BitVec 64) := (wroteFrame c x).readable h.ret.1
  have store (x : BitVec 64) : memStore (saved c) (output c) x = wrote c x := rfl
  simp only [h.outReg, write, bx, bp, ra, sp, store, rb, rp, rr, h.toMemoryPre.retValue,
    h.toMemoryPre.bpValue, h.toMemoryPre.bxValue, h.ret.2, and_self, ↓reduceIte,
    Thread.transfer_returned, Thread.ret_nil]
  refine ⟨⟨rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, wroteFrame c _, ?_⟩
  all_goals first | rfl | exact congrArg (Value.get 64) h.r12 | exact congrArg (Value.get 64) h.r13 |
    exact congrArg (Value.get 64) h.r14 | exact congrArg (Value.get 64) h.r15 |
    exact h.controls | exact h.mask

private theorem at9 : FrameAt (π := π) (img := img) 9 (b9 π) 11 := by
  intro c v h
  apply Blocks.block lookup (b := 9) (k := 6) (n := 5) (by decide : max 1 (counts 9).length ≤ 6)
  rw [Thread.blockStep_enter lookup, b9_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro8, ↓reduceIte]
  apply Blocks.go lookup (body := b3 π) rfl
  refine at3 lookup c _ (h.next ?_)
  scalar_keep_regs v

private theorem at8 : FrameAt (π := π) (img := img) 8 (b8 π) 14 := by
  intro c v h
  apply Blocks.block lookup (b := 8) (k := 3) (n := 11) (by decide : max 1 (counts 8).length ≤ 3)
  rw [Thread.blockStep_enter lookup, b8_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro7, ↓reduceIte]
  apply Blocks.go lookup (body := b9 π) rfl
  refine at9 lookup c _ (h.next ?_)
  scalar_keep_regs v

private theorem at7 : FrameAt (π := π) (img := img) 7 (b7 π) 14 := by
  intro c v h
  apply Blocks.block lookup (b := 7) (k := 3) (n := 11) (by decide : max 1 (counts 7).length ≤ 3)
  rw [Thread.blockStep_enter lookup, b7_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro6, ↓reduceIte]
  apply Blocks.go lookup (body := b9 π) rfl
  refine at9 lookup c _ (h.next ?_)
  scalar_keep_regs v

private theorem at6 : FrameAt (π := π) (img := img) 6 (b6 π) 16 := by
  intro c v h
  apply Blocks.block lookup (b := 6) (k := 2) (n := 14) (by decide : max 1 (counts 6).length ≤ 2)
  rw [Thread.blockStep_enter lookup, b6_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro5, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b3 π) rfl
    apply Blocks.Run.mono (n := 5) (bound := by decide)
    refine at3 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b7 π) rfl
    refine at7 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at5 : FrameAt (π := π) (img := img) 5 (b5 π) 25 := by
  intro c v h
  apply Blocks.block lookup (b := 5) (k := 9) (n := 16) (by decide : max 1 (counts 5).length ≤ 9)
  rw [Thread.blockStep_enter lookup, b5_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro3, (savedFrame c).readable h.consts.ro4, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b8 π) rfl
    apply Blocks.Run.mono (n := 14) (bound := by decide)
    refine at8 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b6 π) rfl
    refine at6 lookup c _ (h.next ?_)
    scalar_keep_regs v

/-- On the short reduction path the only writes are the two saved registers and the caller's result. -/
private theorem at4 : FrameAt (π := π) (img := img) 4 (b4 π) 35 := by
  intro c v h
  apply Blocks.block lookup (b := 4) (k := 10) (n := 25) (by decide : max 1 (counts 4).length ≤ 10)
  rw [Thread.blockStep_enter lookup, b4_eval]
  try extract_lets
  simp only [h.mask, (savedFrame c).readable h.consts.ro0, (savedFrame c).readable h.consts.ro1,
    (savedFrame c).readable h.consts.ro2, ↓reduceIte]
  apply Blocks.go lookup (body := b5 π) rfl
  refine at5 lookup c _ (h.next ?_)
  scalar_keep_regs v

theorem within : SatisfiesWithin img "__rem_pio2f" (spec img.code π) (fun _ => 44) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, pre⟩
  let t : Thread KernelData := ⟨"__rem_pio2f", 0, 0, ⟨c.args, b0 π, c.mem⟩, []⟩
  have run : Blocks.Run img (post c) 44 t := by
    apply Blocks.block lookup (b := 0) (k := 9) (n := 35) (by decide : max 1 (counts 0).length ≤ 9)
    rw [Thread.blockStep_enter lookup, b0_eval]
    have bp : Writable img.code c.mem (Value.get 64 c.args[4] - 8) 8 := pre.bpWrite
    have bx : Writable img.code c.mem (Value.get 64 c.args[4] - 16) 8 := pre.bxWrite
    simp only [bp, writable_memStore_iff, bx, small_branch pre.smallArg, ↓reduceIte]
    apply Blocks.go lookup (body := b4 π) rfl
    exact at4 lookup c _ ⟨pre, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o, exec, result⟩ := run
  refine ⟨t, o, ?_, exec, result⟩
  rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.RemPio2f
