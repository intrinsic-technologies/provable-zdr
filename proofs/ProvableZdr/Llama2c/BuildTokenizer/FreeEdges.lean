import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Llama2c.Img.Evals100

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.free_tokenizer Mallocng
set_option maxRecDepth 12000

theorem lookup : Img.image.func "free_tokenizer"=some (ir Img.place_free_tokenizer) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_free_tokenizer⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="free_tokenizer")) rfl

abbrev Frames := List (Frame KernelData)
noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨"free_tokenizer",i,0,⟨v,b Img.place_free_tokenizer,m⟩,s⟩

def saves (c : Call) := memStore (memStore c.mem (c.rsp-8) (word c.args 5)) (c.rsp-16) (word c.args 3)

theorem savedFrame (c : Call) : KeptBytes c.mem (saves c) [(c.rsp-8,8),(c.rsp-16,8)] :=
  (KeptBytes.store c.mem (c.rsp-8) (word c.args 5)).trans (KeptBytes.store _ (c.rsp-16) (word c.args 3))

structure EntryRoom (c : Call) : Prop where
  bp : Writable Img.image.code c.mem (c.rsp-8) 8
  bx : Writable Img.image.code c.mem (c.rsp-16) 8
  read : Readable c.mem (word c.args 7+24) 4
  count : memLoad c.mem (word c.args 7+24) 32=32000
  apart : ∀ r∈[(c.rsp-8,8),(c.rsp-16,8)], Apart c.mem (word c.args 7+24) 4 r.1 r.2

/-- Save the caller, load the frozen vocabulary count and enter the first
    iteration with RBX equal to zero. -/
theorem enterBlocks (c : Call) (s : Frames) (r : EntryRoom c) :
    ∃ x w, (block 0 b0 c.args c.mem s).blockStep Img.image=.next (block 1 b1 x (saves c) s) ∧
      (block 1 b1 x (saves c) s).blockStep Img.image=.next (block 2 b2 w (saves c) s) ∧
      word w 3=0 ∧ word w 5=word c.args 7 ∧ word w 4=c.rsp-24 ∧ RegistersKeptBut [0,3,4,5,19,20,21] c.args w := by
  have val := ((savedFrame c).load (n:=32) r.read.1 r.apart).trans r.count
  obtain ⟨bp,bx,rd,_,_⟩ := r
  unfold saves Call.rsp word at val
  unfold Call.rsp word at bp bx
  unfold word at rd
  have first : ∃ x, (block 0 b0 c.args c.mem s).blockStep Img.image=.next (block 1 b1 x (saves c) s) ∧
      word x 5=word c.args 7 ∧ word x 4=c.rsp-24 ∧ RegistersKeptBut [0,4,5,19,20,21] c.args x := by
    rw [Thread.blockStep_enter lookup,b0_eval]
    dsimp only
    simp only [bp,writable_memStore_iff,bx,readable_memStore_iff,rd,val,↓reduceIte,BitVec.and_self,
      Refine.testFlags_ZF,Refine.testFlags_SF,Refine.testFlags_OF,BitVec.reduceBEq]
    exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩
  obtain ⟨x,set,bp,sp,held⟩ := first
  have last : ∃ w, (block 1 b1 x (saves c) s).blockStep Img.image=.next (block 2 b2 w (saves c) s) ∧
      word w 3=0 ∧ RegistersKeptBut [3,19,20,21] x w := by
    rw [Thread.blockStep_enter lookup,b1_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨w,next,zero,k⟩ := last
  exact ⟨x,w,set,next,zero,
    (congrArg (Value.get 64) (k.get 5 (by decide) (by decide))).trans bp,(congrArg (Value.get 64) (k.get 4 (by decide) (by decide))).trans sp,
    fun j hj => (k j (by intro e; apply hj; simp_all)).trans (held j (by intro e; apply hj; simp_all))⟩

theorem enter (c : Call) (s : Frames) (r : EntryRoom c) :
    ∃ w, StepsLe Img.image 10 (block 0 b0 c.args c.mem s) (block 2 b2 w (saves c) s) ∧
      word w 3=0 ∧ word w 5=word c.args 7 ∧ word w 4=c.rsp-24 ∧ RegistersKeptBut [0,3,4,5,19,20,21] c.args w := by
  obtain ⟨_,w,first,next,zero,object,sp,held⟩ := enterBlocks c s r
  exact ⟨w,(StepsLe.blockAt (F:=ir Img.place_free_tokenizer) lookup first (by decide : max 1 (counts 0).length≤7)).trans
    (StepsLe.blockAt (F:=ir Img.place_free_tokenizer) lookup next (by decide : max 1 (counts 1).length≤3)),
    zero,object,sp,held⟩

inductive Site where | piece | vocab | scores
  deriving DecidableEq

def Site.label : Site → Nat | .piece => 2 | .vocab => 4 | .scores => 5
noncomputable def Site.body : Site → Placement → Body KernelData | .piece => b2 | .vocab => b4 | .scores => b5
noncomputable def Site.after : Site → Placement → Body KernelData | .piece => b3 | .vocab => b5 | .scores => b6
def Site.guard : Site → BitVec 64 | .piece => 0x404561 | .vocab => 0x40456f | .scores => 0x404578

def Site.ptr (a : Site) (v : Regs) (m : KernelData) := match a with
  | .piece => memLoad m (memLoad m (word v 5) 64+(word v 3 <<< 3)) 64
  | .vocab => memLoad m (word v 5) 64
  | .scores => memLoad m (word v 5+8) 64

def Site.reads (a : Site) (v : Regs) (m : KernelData) := match a with
  | .piece => Readable m (word v 5) 8 ∧ Readable m (memLoad m (word v 5) 64+(word v 3 <<< 3)) 8
  | .vocab => Readable m (word v 5) 8
  | .scores => Readable m (word v 5+8) 8

def Site.child (a : Site) (v w : Regs) (m : KernelData) : Call := ⟨w,memStore m (word v 4-8) a.guard⟩

structure Passed (a : Site) (v w : Regs) (m : KernelData) : Prop where
  pointer : word w 7=a.ptr v m
  sp : word w 4=word v 4-8
  index : word w 3=if a=.piece then word v 3+1 else word v 3
  kept : RegistersKeptBut [0,3,4,7,19,20,21] v w

/-- The piece site reads vocab[RBX], increments RBX before the call and
    pushes its actual return address. The two table sites use their fields. -/
theorem callSite (a : Site) (v : Regs) (m : KernelData) (s : Frames) (rd : a.reads v m) (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ w, (block a.label a.body v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "free" w (a.child v w m).mem
      (.call "free_tokenizer" (a.label+1) (some ⟨64,a.guard⟩)::s)) ∧ Passed a v w m := by
  have pc1 : Img.place_free_tokenizer.pc code 14=0x404561 := by decide +kernel
  have pc2 : Img.place_free_tokenizer.pc code 18=0x40456f := by decide +kernel
  have pc3 : Img.place_free_tokenizer.pc code 20=0x404578 := by decide +kernel
  unfold word at wr
  cases a
  case piece =>
    obtain ⟨one,two⟩ := rd
    unfold word at one two
    simp only [Site.body,Site.label,Thread.blockStep_enter lookup,b2_eval]
    simp only [one,two,wr,↓reduceIte,Thread.transfer_call_fn,pc1]
    exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩
  case vocab =>
    change Readable m (Value.get 64 v[5]) 8 at rd
    simp only [Site.body,Site.label,Thread.blockStep_enter lookup,b4_eval]
    simp only [rd,wr,↓reduceIte,Thread.transfer_call_fn,pc2]
    exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩
  case scores =>
    change Readable m (Value.get 64 v[5]+8) 8 at rd
    simp only [Site.body,Site.label,Thread.blockStep_enter lookup,b5_eval]
    simp only [rd,wr,↓reduceIte,Thread.transfer_call_fn,pc3]
    exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩

/-- The signed loop guard uses the count reloaded after free. -/
theorem again {v m i} (s : Frames) (rd : Readable m (word v 5+24) 4) (size : memLoad m (word v 5+24) 32=32000)
    (ix : word v 3=BitVec.ofNat 64 i) (cap : i≤32000) :
    ∃ w, (block 3 b3 v m s).blockStep Img.image=.next (if i<32000 then block 2 b2 w m s else block 4 b4 w m s) ∧
      RegistersKeptBut [19,20,21] v w := by
  have pos : (BitVec.ofNat 32 i).toInt=i := by
    rw [BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by simp; omega))]; simp; omega
  have test_ : (!( (cmpSpec (32000 : BitVec 32) (BitVec.ofNat 32 i)).ZF || ((cmpSpec (32000 : BitVec 32) (BitVec.ofNat 32 i)).SF != (cmpSpec (32000 : BitVec 32) (BitVec.ofNat 32 i)).OF)))=decide (i<32000) := by
    rw [cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt,pos]; change (!decide ((32000:Int)≤(i: Int)))=_
    by_cases h : i<32000
    · rw [decide_eq_false (by omega),decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega),decide_eq_false h]; rfl
  unfold word at rd size ix
  rw [Thread.blockStep_enter lookup,b3_eval]
  simp only [rd,size,ix,BitVec.setWidth_ofNat_of_le (by decide : 32≤64),test_,↓reduceIte]
  by_cases more : i<32000 <;> simp only [more,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup] <;>
    exact ⟨_,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Free
