import ProvableZdr.Llama2c.RunState.FirstSites
import ProvableZdr.Llama2c.Img.Evals12

namespace ProvableZdr.Llama2c.RunState.Field
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state
set_option maxRecDepth 16000

theorem enterHs (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .hs v m) : Enters .hs v m s := by
  have hidden := input
  have push := room.push
  have pcEq : π.pc code 59 = 0x40164c := linked .hs
  simp only [Input,word] at hidden push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b9_eval]
  dsimp only
  simp only [hidden,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterQ (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .q v m) : Enters .q v m s := by
  have bp := input
  have obj56 : Writable Img.image.code m (word v 3+56) 8 := room.state 56 (by decide) (by decide)
  have obj64 : Writable Img.image.code m (word v 3+64) 8 := room.state 64 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 64 = 0x401661 := linked .q
  simp only [Input,word] at bp obj56 obj64 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b10_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj56,obj64,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterK (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .k v m) : Enters .k v m s := by
  obtain ⟨rd,kv⟩ := input
  have obj72 : Writable Img.image.code m (word v 3+72) 8 := room.state 72 (by decide) (by decide)
  have stk24 : Writable Img.image.code m (word v 4+24) 8 := room.locals 24 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 70 = 0x40167c := linked .k
  simp only [word] at rd kv obj72 stk24 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b11_eval]
  dsimp only
  simp only [writable_memStore_iff,rd,kv,obj72,stk24,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterV (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .v v m) : Enters .v v m s := by
  have bp := input
  have obj80 : Writable Img.image.code m (word v 3+80) 8 := room.state 80 (by decide) (by decide)
  have stk16 : Writable Img.image.code m (word v 4+16) 8 := room.locals 16 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 75 = 0x401692 := linked .v
  simp only [Input,word] at bp obj80 stk16 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b12_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj80,stk16,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterAtt (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .att v m) : Enters .att v m s := by
  obtain ⟨⟨seqRead,seq⟩,headRead,heads⟩ := input
  have obj88 : Writable Img.image.code m (word v 3+88) 8 := room.state 88 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 83 = 0x4016b1 := linked .att
  simp only [word] at seqRead seq headRead heads obj88 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b13_eval]
  dsimp only
  simp only [writable_memStore_iff,seqRead,seq,headRead,heads,obj88,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterLogits (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .logits v m) : Enters .logits v m s := by
  obtain ⟨rd,vocab⟩ := input
  have obj96 : Writable Img.image.code m (word v 3+96) 8 := room.state 96 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 88 = 0x4016c7 := linked .logits
  simp only [word] at rd vocab obj96 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b14_eval]
  dsimp only
  simp only [writable_memStore_iff,rd,vocab,obj96,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterKeyCache (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .keyCache v m) : Enters .keyCache v m s := by
  obtain ⟨bp,⟨layerRead,layers⟩,kvRead,kv⟩ := input
  have obj104 : Writable Img.image.code m (word v 3+104) 8 := room.state 104 (by decide) (by decide)
  have stk0 : Writable Img.image.code m (word v 4) 8 := by simpa only [BitVec.add_zero] using room.locals 0 8 (by decide)
  have push := room.push
  have pcEq : π.pc code 97 = 0x4016ec := linked .keyCache
  simp only [spill,word] at bp layerRead layers kvRead kv obj104 stk0 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b15_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,layerRead,layers,kvRead,kv,obj104,stk0,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enterValueCache (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input .valueCache v m) : Enters .valueCache v m s := by
  have bp := input
  have obj112 : Writable Img.image.code m (word v 3+112) 8 := room.state 112 (by decide) (by decide)
  have push := room.push
  have pcEq : π.pc code 102 = 0x401700 := linked .valueCache
  simp only [Input,word] at bp obj112 push
  unfold Enters block
  simp only [body]
  rw [Thread.blockStep_enter lookup,b16_eval]
  dsimp only
  simp only [writable_memStore_iff,bp,obj112,push,pcEq,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  constructor <;> first | rfl | assumption

theorem enter (f : Field) (v : Regs) (m : KernelData) (s : Frames) (room : Room v m)
    (input : Input f v m) : Enters f v m s := by
  cases f with
  | x => exact enterX v m s room input
  | xb => exact enterXb v m s room input
  | xb2 => exact enterXb2 v m s room input
  | hb => exact enterHb v m s room input
  | hb2 => exact enterHb2 v m s room input
  | xq => exact enterXq v m s room input
  | xs => exact enterXs v m s room input
  | hq => exact enterHq v m s room input
  | hs => exact enterHs v m s room input
  | q => exact enterQ v m s room input
  | k => exact enterK v m s room input
  | v => exact enterV v m s room input
  | att => exact enterAtt v m s room input
  | logits => exact enterLogits v m s room input
  | keyCache => exact enterKeyCache v m s room input
  | valueCache => exact enterValueCache v m s room input

end ProvableZdr.Llama2c.RunState.Field
