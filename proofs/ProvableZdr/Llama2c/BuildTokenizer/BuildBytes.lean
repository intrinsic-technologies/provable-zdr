import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.Img.Evals95
import ProvableZdr.Llama2c.Img.Evals96
import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs

namespace ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 16000

def rom (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x4134b0+16*i)
def dest (object : BitVec 64) (i : Nat) := object+BitVec.ofNat 64 (32+16*i)
private def loadIndex (i : Nat) := if i=0 then 18 else if i=1 then 23 else 22+2*i

/-- The 32 aligned loads in the binary address consecutive vectors of eight
    two-byte pieces. Their RIP-relative displacements include both special
    loads interleaved with the score and sorted-table pointer stores. -/
theorem sourceAddresses : ∀ i : Fin 32,
    Img.place_build_tokenizer.pc code (loadIndex i)+8+(Img.place_build_tokenizer.rel32 code (i.val+2)).signExtend 64=rom i ∧
    Nat.mod (rom i).toNat 16=0 := by decide +kernel

theorem romBytes : ∀ i : Fin 256,
    Musl.Stdio.Formats.runqElf.readLE (0x134b0+2*i.val) 2=i.val := by
  decide +kernel

structure Room (m : KernelData) (p : BitVec 64) : Prop where
  source : ∀ i : Fin 32, Readable m (rom i) 16
  dest : ∀ i : Fin 32, Writable Img.image.code m (dest p i) 16
  scores : Writable Img.image.code m (p+8) 8
  sorted : Writable Img.image.code m (p+16) 8

private theorem Room.load {m p} (h : Room m p) (i : Fin 32) :
    Readable m (Img.place_build_tokenizer.pc code (loadIndex i)+8+(Img.place_build_tokenizer.rel32 code (i.val+2)).signExtend 64) 16 ∧
    Nat.mod (Img.place_build_tokenizer.pc code (loadIndex i)+8+(Img.place_build_tokenizer.rel32 code (i.val+2)).signExtend 64).toNat 16=0 := by
  rw [(sourceAddresses i).1]; exact ⟨h.source i,(sourceAddresses i).2⟩

/-- Each vector is read from the memory produced by all preceding writes. -/
def copy (obj : BitVec 64) (i : Nat) : Nat → KernelData → KernelData
  | 0,m => m
  | n+1,m => copy obj (i+1) n (memStore m (dest obj i) (memLoad m (rom i) 128))

def initial (v : Regs) (m : KernelData) :=
  let p := word v 5
  let a := memStore m (p+8) (word v 0)
  let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
  let c := memStore b (p+16) (0:BitVec 64)
  copy p 2 3 (memStore c (dest p 1) (memLoad b (rom 1) 128))

inductive Group where | first | second | third

def Group.label : Group → Nat | .first => 3 | .second => 4 | .third => 5
def Group.start : Group → Nat | .first => 5 | .second => 12 | .third => 19
noncomputable def Group.body : Group → Placement → Body KernelData | .first => b3 | .second => b4 | .third => b5
noncomputable def Group.next : Group → Placement → Body KernelData | .first => b4 | .second => b5 | .third => b6

/-- The release binary stores its score pointer, clears sorted_vocab and
    copies the first five byte-piece vectors while selecting fopen's path and mode. -/
theorem beginCopy (v : Regs) (m : KernelData) (s : Frames) (room : Room m (word v 5)) :
    ∃ w, (block 2 b2 v m s).blockStep Img.image=.next (block 3 b3 w (initial v m) s) ∧
      word w 7=word v 3 ∧ word w 6=0x413010 ∧ RegistersKeptBut [6,7,23] v w := by
  rw [Thread.blockStep_enter lookup,b2_eval]
  dsimp only
  simp only [readable_memStore_iff,writable_memStore_iff]
  erw [ite_eq_left room.scores,ite_eq_left room.sorted,
      ite_eq_left (room.load 0),ite_eq_left (room.dest 0),
      ite_eq_left (room.load 1),ite_eq_left (room.dest 1),
      ite_eq_left (room.load 2),ite_eq_left (room.dest 2),
      ite_eq_left (room.load 3),ite_eq_left (room.dest 3),
      ite_eq_left (room.load 4),ite_eq_left (room.dest 4)]

  rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

/-- The three middle blocks copy seven vectors each, with all GPRs preserved. -/
theorem copyGroup (g : Group) (v : Regs) (m : KernelData) (s : Frames) (room : Room m (word v 5)) :
    ∃ w, (block g.label g.body v m s).blockStep Img.image=
      .next (block (g.label+1) g.next w (copy (word v 5) g.start 7 m) s) ∧ RegistersKeptBut [23] v w := by
  cases g <;> simp only [Group.label,Group.body,Group.next,Group.start,Thread.blockStep_enter lookup,b3_eval,b4_eval,b5_eval]
  all_goals simp only [readable_memStore_iff,writable_memStore_iff]
  case first =>
    erw [ite_eq_left (room.load 5),ite_eq_left (room.dest 5),
      ite_eq_left (room.load 6),ite_eq_left (room.dest 6),
      ite_eq_left (room.load 7),ite_eq_left (room.dest 7),
      ite_eq_left (room.load 8),ite_eq_left (room.dest 8),
      ite_eq_left (room.load 9),ite_eq_left (room.dest 9),
      ite_eq_left (room.load 10),ite_eq_left (room.dest 10),
      ite_eq_left (room.load 11),ite_eq_left (room.dest 11)]

    rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,by program_kept_but⟩
  case second =>
    erw [ite_eq_left (room.load 12),ite_eq_left (room.dest 12),
      ite_eq_left (room.load 13),ite_eq_left (room.dest 13),
      ite_eq_left (room.load 14),ite_eq_left (room.dest 14),
      ite_eq_left (room.load 15),ite_eq_left (room.dest 15),
      ite_eq_left (room.load 16),ite_eq_left (room.dest 16),
      ite_eq_left (room.load 17),ite_eq_left (room.dest 17),
      ite_eq_left (room.load 18),ite_eq_left (room.dest 18)]

    rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,by program_kept_but⟩
  case third =>
    erw [ite_eq_left (room.load 19),ite_eq_left (room.dest 19),
      ite_eq_left (room.load 20),ite_eq_left (room.dest 20),
      ite_eq_left (room.load 21),ite_eq_left (room.dest 21),
      ite_eq_left (room.load 22),ite_eq_left (room.dest 22),
      ite_eq_left (room.load 23),ite_eq_left (room.dest 23),
      ite_eq_left (room.load 24),ite_eq_left (room.dest 24),
      ite_eq_left (room.load 25),ite_eq_left (room.dest 25)]

    rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,by program_kept_but⟩

/-- The final six vectors precede the linked fopen call. -/
theorem openCall (v : Regs) (m : KernelData) (s : Frames) (room : Room m (word v 5))
    (wr : Writable Img.image.code m (Build.slot v) 8) :
    ∃ w, (block 6 b6 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "fopen" w
      (pushed v (copy (word v 5) 26 6 m) 0x404402) (frames 7 0x404402 s)) ∧
      word w 4=Build.slot v ∧ RegistersKeptBut [4,23] v w := by
  have guard : Img.place_build_tokenizer.pc code 87=0x404402 := by decide +kernel
  rw [Thread.blockStep_enter lookup,b6_eval]
  dsimp only
  simp only [readable_memStore_iff,writable_memStore_iff]
  erw [ite_eq_left (room.load 26),ite_eq_left (room.dest 26),
      ite_eq_left (room.load 27),ite_eq_left (room.dest 27),
      ite_eq_left (room.load 28),ite_eq_left (room.dest 28),
      ite_eq_left (room.load 29),ite_eq_left (room.dest 29),
      ite_eq_left (room.load 30),ite_eq_left (room.dest 30),
      ite_eq_left (room.load 31),ite_eq_left (room.dest 31),ite_eq_left wr]
  rw [Thread.transfer_call_fn,guard]
  exact ⟨_,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
