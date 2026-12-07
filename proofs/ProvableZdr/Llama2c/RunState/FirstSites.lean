import ProvableZdr.Llama2c.RunState.Sites
import ProvableZdr.Llama2c.Img.Evals10
import ProvableZdr.Llama2c.Img.Evals11

namespace ProvableZdr.Llama2c.RunState.Field
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state
set_option maxRecDepth 16000

/-- One linked call block, with the exact pre-call stores and live registers. -/
def Enters (f : Field) (v : Regs) (m : KernelData) (s : Frames) : Prop :=
  ∃ w, (block f.label f.body v m s).blockStep Img.image =
    .ofOption (Thread.enterFn Img.image "calloc" w (f.pushed v m) (f.frames s)) ∧ Args f v w

private theorem divOk :
    IdivDefined (cwdSpec ((32 : BitVec 32)*4096) ++ (32 : BitVec 32)*4096) (32 : BitVec 32) := by decide

private theorem divValue :
    (idivResult (cwdSpec ((32 : BitVec 32)*4096) ++ (32 : BitVec 32)*4096) (32 : BitVec 32)).1 = 4096 := by decide

theorem enterX (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .x v m) : Enters .x v m s := by
  obtain ⟨bp,⟨kvRead,kv⟩,headRead,heads⟩ := input
  have stk0 : Writable Img.image.code m (word v 4) 4 := by simpa only [BitVec.add_zero] using room.locals 0 4 (by decide)
  have stk12 : Writable Img.image.code m (word v 4+12) 4 := room.locals 12 4 (by decide)
  have push := room.push
  have pcEq : π.pc code 20 = 0x4015a7 := linked .x
  simp only [word] at bp kvRead kv headRead heads stk0 stk12 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b1_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,kvRead,kv,headRead,heads,stk0,stk12,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  simp only [show (4096 : BitVec 64).setWidth 32 = 4096 by decide, divOk, divValue, ↓reduceIte, Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterXb (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .xb v m) : Enters .xb v m s := by
  have bp := input
  have obj0 : Writable Img.image.code m (word v 3) 8 := by simpa only [BitVec.add_zero] using room.state 0 (by decide) (by decide)
  have stk56 : Writable Img.image.code m (word v 4+56) 8 := room.locals 56 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 25 = 0x4015bc := linked .xb
  simp only [Input,word] at bp obj0 stk56 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b2_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj0,stk56,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterXb2 (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .xb2 v m) : Enters .xb2 v m s := by
  have bp := input
  have obj8 : Writable Img.image.code m (word v 3+8) 8 := room.state 8 (by decide) (by decide)
  have stk48 : Writable Img.image.code m (word v 4+48) 8 := room.locals 48 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 30 = 0x4015d2 := linked .xb2
  simp only [Input,word] at bp obj8 stk48 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b3_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj8,stk48,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterHb (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .hb v m) : Enters .hb v m s := by
  obtain ⟨rd,hidden⟩ := input
  have obj16 : Writable Img.image.code m (word v 3+16) 8 := room.state 16 (by decide) (by decide)
  have stk40 : Writable Img.image.code m (word v 4+40) 8 := room.locals 40 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 36 = 0x4015ed := linked .hb
  simp only [word] at rd hidden obj16 stk40 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b4_eval]
  dsimp only
  simp only [writable_memStore_iff,rd,hidden,obj16,stk40,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterHb2 (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .hb2 v m) : Enters .hb2 v m s := by
  have hidden := input
  have obj24 : Writable Img.image.code m (word v 3+24) 8 := room.state 24 (by decide) (by decide)
  have stk32 : Writable Img.image.code m (word v 4+32) 8 := room.locals 32 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 41 = 0x401603 := linked .hb2
  simp only [Input,word] at hidden obj24 stk32 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b5_eval]
  dsimp only
  simp only [writable_memStore_iff,hidden,obj24,stk32,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterXq (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .xq v m) : Enters .xq v m s := by
  have bp := input
  have obj32 : Writable Img.image.code m (word v 3+32) 8 := room.state 32 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 46 = 0x401617 := linked .xq
  simp only [Input,word] at bp obj32 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b6_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj32,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterXs (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .xs v m) : Enters .xs v m s := by
  have bp := input
  have push := room.push
  have pcEq : π.pc code 50 = 0x401627 := linked .xs
  simp only [Input,word] at bp push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b7_eval]
  dsimp only
  simp only [bp,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterHq (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .hq v m) : Enters .hq v m s := by
  have hidden := input
  have obj40 : Writable Img.image.code m (word v 3+40) 8 := room.state 40 (by decide) (by decide)
  have obj48 : Writable Img.image.code m (word v 3+48) 8 := room.state 48 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 55 = 0x40163c := linked .hq
  simp only [Input,word] at hidden obj40 obj48 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b8_eval]
  dsimp only
  simp only [writable_memStore_iff,hidden,obj40,obj48,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

end ProvableZdr.Llama2c.RunState.Field
