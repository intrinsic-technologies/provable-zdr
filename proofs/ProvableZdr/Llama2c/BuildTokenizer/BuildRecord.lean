import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 12000

noncomputable def Field.successBody : Field → Placement → Body KernelData
  | .header => b10 | .score => b14 | .length => b16 | .piece => b19

theorem fullRead (f : Field) (v : Regs) (m : KernelData) (s : Frames) (one : word v 0=1) :
    ∃ w, (block (f.label+1) f.afterBody v m s).blockStep Img.image=.next (block (f.label+2) f.successBody w m s) ∧
      RegistersKeptBut [19] v w := by
  change Value.get 64 v[0]=1 at one
  cases f <;> simp only [Field.label,Field.afterBody,Field.successBody,Thread.blockStep_enter lookup,
    b9_eval,b13_eval,b15_eval,b18_eval,cmpSpec_ZF,one,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    <;> exact ⟨_,rfl,by program_kept_but⟩

def recordLen (v : Regs) (m : KernelData) := memLoad m (word v 4+12) 32
def recordSlot (v : Regs) (m : KernelData) := memLoad m (word v 5) 64 + (word v 3 <<< 1)
def piecePtr (v : Regs) (m : KernelData) := memLoad m (recordSlot v m) 64
def terminator (v : Regs) (m : KernelData) := piecePtr v m + (recordLen v m).signExtend 64

/-- The per-record malloc argument and the typed vocabulary slot held across it.
    At i=0 the slot equals the vocabulary table pointer, including NULL. -/
theorem pieceMalloc (v : Regs) (m : KernelData) (s : Frames)
    (len : Readable m (word v 4+12) 4) (table : Readable m (word v 5) 8)
    (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block 16 b16 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "malloc" w
      (pushed v m 0x404499) (frames 17 0x404499 s)) ∧ word w 7=((recordLen v m)+1).signExtend 64 ∧
      w[14]=⟨64,recordSlot v m⟩ ∧ w[15]=⟨64,(recordLen v m).setWidth 64⟩ ∧ word w 4=slot v ∧
      RegistersKeptBut [0,4,7,14,15] v w := by
  have ret : Img.place_build_tokenizer.pc code 122=0x404499 := by decide +kernel
  change Readable m (Value.get 64 v[4]+12) 4 at len
  change Readable m (Value.get 64 v[5]) 8 at table
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  rw [Thread.blockStep_enter lookup,b16_eval]
  dsimp only
  rw [ite_eq_left len,ite_eq_left table,ite_eq_left wr,Thread.transfer_call_fn,ret]
  refine ⟨_,rfl,?_,rfl,rfl,rfl,by program_kept_but⟩
  change (((recordLen v m).setWidth 64+1#64).setWidth 32).signExtend 64=((recordLen v m)+1).signExtend 64
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

/-- The last block writes a single NUL and advances the byte stride by four.
    Only the final record goes directly to fclose. -/
theorem finishPiece (v : Regs) (m : KernelData) (s : Frames)
    (len : Readable m (word v 4+12) 4) (table : Readable m (word v 5) 8)
    (slotRead : Readable m (recordSlot v m) 8) (wr : Writable Img.image.code m (terminator v m) 1) :
    let mem := memStore m (terminator v m) (0:BitVec 8)
    ∃ w, (block 19 b19 v m s).blockStep Img.image=.next (if word v 13=word v 3+4 then block 20 b20 w mem s else block 12 b12 w mem s) ∧
      word w 3=word v 3+4 ∧ RegistersKeptBut [0,2,3,19] v w := by
  change Readable m (Value.get 64 v[4]+12) 4 at len
  change Readable m (Value.get 64 v[5]) 8 at table
  unfold recordSlot word at slotRead
  unfold terminator piecePtr recordSlot recordLen word at wr
  dsimp only
  rw [Thread.blockStep_enter lookup,b19_eval]
  dsimp only
  rw [ite_eq_left table,ite_eq_left len,ite_eq_left slotRead,ite_eq_left wr]
  have flag : (Value.get 64 v[13] == Value.get 64 v[3]+4) = decide (word v 13=word v 3+4) := by
    by_cases h : word v 13=word v 3+4
    · exact (beq_iff_eq.mpr h).trans (decide_eq_true h).symm
    · exact (beq_eq_false_iff_ne.mpr h).trans (decide_eq_false h).symm
  by_cases done_ : word v 13=word v 3+4
  all_goals
    simp only [cmpSpec_ZF,flag,done_,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?where_,?_⟩
    case where_ => rfl
    exact ⟨rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
