import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.Img.Evals94
import ProvableZdr.Llama2c.Musl.Fn.StackWords

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 14000

def savedWords (c : Call) : List (Fin 11 × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),(5,word c.args 5),(6,word c.args 3)]

def countMem (c : Call) := memStore (StackWords.save c (savedWords c) c.mem) (word c.args 7+24) (32000:BitVec 32)
def firstMem (c : Call) := memStore (countMem c) (c.rsp-80) (0x40420f:BitVec 64)

structure TableArgs (c : Call) (w : Regs) : Prop where
  bytes : word w 7=256000
  sp : word w 4=c.rsp-80
  path : word w 3=word c.args 6
  object : word w 5=word c.args 7
  scoreBytes : word w 13=128000
  vocabSize : word w 15=32000
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

/-- Save the six caller words, install vocab_size and enter malloc(32000*8).
    The score-table size and pathname remain live in R13 and RBX. -/
theorem tableMalloc (c : Call) (s : Frames) (room : StackWords.Room 10 c)
    (vocab : (word c.args 2).setWidth 32=32000) (count : Writable Img.image.code c.mem (word c.args 7+24) 4) :
    ∃ w, (block 0 b0 c.args c.mem s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "malloc" w (firstMem c) (frames 1 0x40420f s)) ∧ TableArgs c w := by
  have ret : Img.place_build_tokenizer.pc code 15=0x40420f := by decide +kernel
  have wr (i : Fin 11) (positive : i≠0) : Writable Img.image.code c.mem (Value.get 64 c.args[4]-BitVec.ofNat 64 (8*i.val)) 8 :=
    room.write i positive
  change (Value.get 64 c.args[2]).setWidth 32=32000 at vocab
  change Writable Img.image.code c.mem (Value.get 64 c.args[7]+24) 4 at count
  rw [Thread.blockStep_enter lookup,b0_eval]
  dsimp only
  simp only [writable_memStore_iff,vocab]
  erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
    ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),
    ite_eq_left count,ite_eq_left (wr 10 (by decide)),Thread.transfer_call_fn,ret]
  exact ⟨_,rfl,by constructor <;> rfl⟩

/-- Install the first allocation, including NULL, and enter malloc for the
    score array. No write passes through the vocabulary allocation here. -/
theorem scoreMalloc (v : Regs) (m : KernelData) (s : Frames) (room : Writable Img.image.code m (word v 5) 8)
    (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block 1 b1 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "malloc" w
      (pushed v (memStore m (word v 5) (word v 0)) 0x40421b) (frames 2 0x40421b s)) ∧
      word w 7=word v 13 ∧ word w 4=slot v ∧ RegistersKeptBut [4,7] v w := by
  have ret : Img.place_build_tokenizer.pc code 18=0x40421b := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[5]) 8 at room
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  rw [Thread.blockStep_enter lookup,b1_eval]
  dsimp only
  rw [ite_eq_left room]; simp only [writable_memStore_iff,ite_eq_left wr,Thread.transfer_call_fn,ret]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
