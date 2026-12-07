import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Img.Evals97
import ProvableZdr.Llama2c.Img.Evals98
import ProvableZdr.Llama2c.Img.Evals99
import LinuxUserProofs.VM.BlockTactics

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 16000

theorem lookup : Img.image.func "build_tokenizer" = some (ir Img.place_build_tokenizer) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_build_tokenizer⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="build_tokenizer")) rfl

abbrev Frames := List (Frame KernelData)
noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) (s : Frames) :
    Thread KernelData := ⟨"build_tokenizer",i,0,⟨v,b Img.place_build_tokenizer,m⟩,s⟩

abbrev slot (v : Regs) := word v 4 - 8
abbrev frames (i : Nat) (pc : BitVec 64) (s : Frames) : Frames := .call "build_tokenizer" i (some ⟨64,pc⟩)::s
abbrev pushed (v : Regs) (m : KernelData) (pc : BitVec 64) := memStore m (slot v) pc

inductive Field where | header | score | length | piece

def Field.label : Field → Nat | .header => 8 | .score => 12 | .length => 14 | .piece => 17
noncomputable def Field.body : Field → Placement → Body KernelData
  | .header => b8 | .score => b12 | .length => b14 | .piece => b17
def Field.pc : Field → BitVec 64 | .header => 0x404424 | .score => 0x404459 | .length => 0x40447a | .piece => 0x4044af

def Field.dst (f : Field) (v : Regs) (m : KernelData) : BitVec 64 := match f with
  | .header => word v 5+28
  | .score => memLoad m (word v 5+8) 64 + word v 3
  | .length => word v 4+12
  | .piece => word v 0

def Field.size (f : Field) (v : Regs) : BitVec 64 :=
  match f with | .piece => ((word v 15).setWidth 32).signExtend 64 | _ => 4
def Field.file (f : Field) (v : Regs) : BitVec 64 :=
  match f with | .header => word v 0 | _ => word v 12
def Field.store (f : Field) (v : Regs) (m : KernelData) :=
  match f with | .piece => memStore m (word v 14) (word v 0) | _ => m

/-- Selecting a field accounts for the load of the score-table pointer
    and the store of malloc's return through the pointer-table entry. -/
def Field.room (f : Field) (v : Regs) (m : KernelData) : Prop := match f with
  | .score => Readable m (word v 5+8) 8
  | .piece => Writable Img.image.code m (word v 14) 8
  | _ => True

structure ReadArgs (f : Field) (v w : Regs) (m : KernelData) : Prop where
  dst : word w 7 = f.dst v m
  size : word w 6 = f.size v
  one : word w 2 = 1
  file : word w 1 = f.file v
  savedFile : word w 12 = f.file v
  stack : word w 4 = slot v
  df : w[22]=v[22]
  bx : w[3]=v[3]
  bp : w[5]=v[5]
  r13 : w[13]=v[13]
  r14 : w[14]=v[14]
  r15 : w[15]=v[15]
  controls : savedControls w=savedControls v

/-- All four one-item reads with their actual arguments, memory and guarded
    continuations, including a null piece pointer returned by malloc. -/
theorem readCall (f : Field) (v : Regs) (m : KernelData) (s : Frames)
    (args : f.room v m) (push : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block f.label f.body v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fread" w (pushed v (f.store v m) f.pc) (frames (f.label+1) f.pc s)) ∧
      ReadArgs f v w m := by
  have pcH : Img.place_build_tokenizer.pc code 95=Field.header.pc := by decide +kernel
  have pcS : Img.place_build_tokenizer.pc code 107=Field.score.pc := by decide +kernel
  have pcL : Img.place_build_tokenizer.pc code 114=Field.length.pc := by decide +kernel
  have pcP : Img.place_build_tokenizer.pc code 128=Field.piece.pc := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at push
  cases f <;> simp only [Field.label,Field.body,Thread.blockStep_enter lookup]
  case header =>
    rw [b8_eval]; dsimp only
    rw [ite_eq_left push,Thread.transfer_call_fn,pcH]
    exact ⟨_,rfl,by constructor <;> rfl⟩
  case score =>
    change Readable m (Value.get 64 v[5]+8) 8 at args
    rw [b12_eval]; dsimp only
    rw [ite_eq_left args,ite_eq_left push,Thread.transfer_call_fn,pcS]
    exact ⟨_,rfl,by constructor <;> rfl⟩
  case length =>
    rw [b14_eval]; dsimp only
    rw [ite_eq_left push,Thread.transfer_call_fn,pcL]
    exact ⟨_,rfl,by constructor <;> rfl⟩
  case piece =>
    change Writable Img.image.code m (Value.get 64 v[14]) 8 at args
    rw [b17_eval]; dsimp only
    rw [ite_eq_left args]
    simp only [writable_memStore_iff,ite_eq_left push,Thread.transfer_call_fn,pcP]
    exact ⟨_,rfl,by constructor <;> rfl⟩

/-- Public fclose receives the FILE kept in R12, returning to the epilogue. -/
theorem closeCall (v : Regs) (m : KernelData) (s : Frames) (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block 20 b20 v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fclose" w (pushed v m 0x4044db) (frames 21 0x4044db s)) ∧
      word w 7=word v 12 ∧ word w 4=slot v ∧ RegistersKeptBut [4,7] v w := by
  have pc : Img.place_build_tokenizer.pc code 139=0x4044db := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  rw [Thread.blockStep_enter lookup,b20_eval]
  dsimp only
  rw [ite_eq_left wr,Thread.transfer_call_fn,pc]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
