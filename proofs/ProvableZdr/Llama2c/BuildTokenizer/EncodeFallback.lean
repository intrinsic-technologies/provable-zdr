import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.Img.Evals107

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode

/-- The compiler unrolls the byte fallback into four separate append sites. -/
inductive ByteSite where | first | second | third | fourth

def ByteSite.offset : ByteSite → Nat | .first => 0 | .second => 1 | .third => 2 | .fourth => 3
noncomputable def ByteSite.body : ByteSite → Placement → Body KernelData
  | .first => b39 | .second => b40 | .third => b41 | .fourth => b42

def ByteSite.source (a : ByteSite) (v : Regs) : BitVec 64 :=
  word v 12 + BitVec.ofNat 64 a.offset

def ByteSite.dest (a : ByteSite) (v : Regs) (m : KernelData) : BitVec 64 := match a with
  | .first => word v 2
  | _ => word v 5+((memLoad m (word v 14) 32).signExtend 64 <<< 2)

def ByteSite.count (a : ByteSite) (v : Regs) (m : KernelData) : BitVec 32 := match a with
  | .first => (word v 1).setWidth 32
  | _ => ((memLoad m (word v 14) 32).signExtend 64+1#64).setWidth 32

def ByteSite.store (a : ByteSite) (v : Regs) (m : KernelData) :=
  memStore (memStore m (word v 14) (a.count v m)) (a.dest v m)
    ((memLoad m (a.source v) 8).setWidth 32+3#32)

def ByteSite.more (a : ByteSite) (v : Regs) : Bool := match a with
  | .first => word v 15 != 1 | .second => word v 15 != 2
  | .third => word v 15 == 4 | .fourth => false

noncomputable def ByteSite.nextBody : ByteSite → Placement → Body KernelData
  | .first => b40 | .second => b41 | .third => b42 | .fourth => b43

structure ByteRoom (a : ByteSite) (v : Regs) (m : KernelData) : Prop where
  byte : Readable m (a.source v) 1
  readCount : Readable m (word v 14) 4
  count : Writable Img.image.code m (word v 14) 4
  token : Writable Img.image.code m (a.dest v m) 4

/-- Each site increments the count and stores the zero-extended byte plus three.
    The fourth site always continues to the input-cursor update. -/
theorem fallbackStep (a : ByteSite) (v : Regs) (m : KernelData) (s : Frames) (room : ByteRoom a v m) :
    ∃ w, (block (39+a.offset) a.body v m s).blockStep Img.image=.next
      (if a.more v then block (40+a.offset) a.nextBody w (a.store v m) s else block 43 b43 w (a.store v m) s) ∧
      RegistersKeptBut [0,1,2,19] v w := by
  obtain ⟨src,rd,wr,dst⟩ := room
  cases a <;> simp only [ByteSite.source,ByteSite.dest,ByteSite.offset,
    BitVec.add_zero,word] at src rd wr dst
  all_goals
    simp only [ByteSite.body,ByteSite.offset,ByteSite.nextBody,ByteSite.more,ByteSite.store,ByteSite.dest,
      ByteSite.count,ByteSite.source,word,Nat.reduceAdd,BitVec.ofNat_eq_ofNat,BitVec.add_zero,
      Thread.blockStep_enter encodeFn,b39_eval,b40_eval,b41_eval,b42_eval,src,rd,wr,writable_memStore_iff,
      dst,↓reduceIte,cmpSpec_ZF,bne]
  case third =>
    have choices (b : Bool) : b=true ∨ b=false := by cases b <;> simp
    rcases choices (Value.get 64 v[15] == 4#64) with h|h <;>
      simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
      exact ⟨_,rfl,by program_kept_but⟩
  all_goals
    first | split | skip
    all_goals
      simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,by program_kept_but⟩

theorem ByteSite.frame (a : ByteSite) (v : Regs) (m : KernelData) :
    KeptBytes m (a.store v m) [(word v 14,4),(a.dest v m,4)] :=
  (KeptBytes.store m (word v 14) (a.count v m)).trans (KeptBytes.store _ _ _)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
