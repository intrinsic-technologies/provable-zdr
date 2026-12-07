import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.Img.Evals103

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode

def scoreAddr (v : Regs) (m : KernelData) : BitVec 64 :=
  memLoad m (word v 13+8) 64+(((word v 0).setWidth 32).signExtend 64 <<< 2)

structure ScoreChoice where
  won : Bool
  maximum : BitVec 32

/-- COMISS and MAXSS use the floating-point controls of the actual machine.
    An unordered or equal candidate cannot replace the saved ID or position. -/
def compareScore (mx new old : BitVec 32) : ScoreChoice :=
  let a := movsLoadSpec 32 new
  let b := (movsLoadSpec 32 old).setWidth 32
  let flags := comisFlags 32 mx a b
  let after := mxOr mx (comisExc 32 mx a b)
  ⟨!(flags.CF || flags.ZF),movsStoreSpec 32 (maxsSpec 32 after a b)⟩

def scoreChoice (v : Regs) (m : KernelData) :=
  compareScore (v[39].get 32) (memLoad m (scoreAddr v m) 32) (memLoad m (word v 4+8) 32)

def ScoreChoice.id (pick : ScoreChoice) (v : Regs) (m : KernelData) : BitVec 32 :=
  if pick.won then (word v 0).setWidth 32 else memLoad m (word v 4+4) 32

def ScoreChoice.position (pick : ScoreChoice) (v : Regs) : BitVec 32 :=
  if pick.won then (word v 15).setWidth 32 else (word v 3).setWidth 32

def scoreStore (pick : ScoreChoice) (v : Regs) (m : KernelData) :=
  memStore (memStore m (word v 4+4) (pick.id v m)) (word v 4+8) pick.maximum

structure ScoreRoom (v : Regs) (m : KernelData) : Prop where
  table : Readable m (word v 13+8) 8
  score : Readable m (scoreAddr v m) 4
  old : Readable m (word v 4+8) 4
  id : Readable m (word v 4+4) 4
  saveId : Writable Img.image.code m (word v 4+4) 4
  saveScore : Writable Img.image.code m (word v 4+8) 4
  masks : (v[39].get 32).extractLsb' 7 6=63

/-- The two conditional moves keep the ID and position of the same pair.
    The footprint consists of the two four-byte spills in the merge frame. -/
theorem scoreStep (v : Regs) (m : KernelData) (s : Frames) (r : ScoreRoom v m) :
    let pick := scoreChoice v m
    ∃ w, (block 12 b12 v m s).blockStep Img.image=.next (block 13 b13 w (scoreStore pick v m) s) ∧
      word w 3=(pick.position v).setWidth 64 ∧ savedControls w=savedControls v ∧
      RegistersKeptBut [0,1,2,3,16,19,23,24,39] v w := by
  dsimp only
  obtain ⟨table,score,old,id,saveId,saveScore,masks⟩ := r
  unfold scoreAddr at score
  unfold word at table score old id saveId saveScore
  rw [Thread.blockStep_enter encodeFn,b12_eval]
  simp only [table,score,old,masks,id,saveId,writable_memStore_iff,saveScore,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  have selectId (f : Bool) (older newer : BitVec 32) :
      (if f then older else newer)=(if !f then newer else older) := by cases f <;> rfl
  refine ⟨?_,?path,?position,?ctrl,?kept⟩
  case path =>
    unfold scoreStore ScoreChoice.id scoreChoice compareScore scoreAddr word
    rw [selectId _ (memLoad m (Value.get 64 v[4]+4) 32) ((Value.get 64 v[0]).setWidth 32)]
    rfl
  case position => rfl
  case ctrl => exact savedControls_mxOr2 rfl rfl
  case kept => program_kept_but

end ProvableZdr.Llama2c.BuildTokenizer.Encode
