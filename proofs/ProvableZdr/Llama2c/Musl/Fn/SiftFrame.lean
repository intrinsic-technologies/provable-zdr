import ProvableZdr.Llama2c.Musl.Fn.SiftWalk
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Img.Evals469

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

structure SiftCall extends Call where
  base : BitVec 64
  root : Tree
  words : Nat → List UInt8

def SiftCall.table (c : SiftCall) : Table :=
  ⟨c.root, c.base, c.rsp-1016, word c.args 9, c.words⟩

abbrev Slot := Fin 167
def SiftCall.spills (c : SiftCall) : List (Slot × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),
   (5,word c.args 5),(6,word c.args 3)]

def SiftCall.locals (c : SiftCall) : List (Slot × BitVec 64) :=
  [(122,16), (125,cell c.base c.root.root), (126,0x401560), (123,c.table.lp),
   (121,cell c.base c.root.root), (124,slot c.toCall (121 : Slot))]

def SiftCall.entryMem (c : SiftCall) := save c.toCall (c.spills ++ c.locals) c.mem

structure Args (c : SiftCall) : Prop where
  root : word c.args 7 = cell c.base c.root.root
  width : word c.args 6 = 16
  comparator : word c.args 2 = 0x40c08c
  context : word c.args 1 = 0x401560
  rank : (word c.args 8).setWidth 32 = BitVec.ofNat 32 c.root.rank

private structure Pushed (c : SiftCall) (u : Regs) : Prop where
  sp : word u 4 = c.table.sp
  head : word u 14 = cell c.base c.root.root
  cmp : word u 13 = 0x40c08c
  rank : (word u 3).setWidth 32 = BitVec.ofNat 32 c.root.rank
  width : word u 6 = 16
  argRoot : word u 7 = cell c.base c.root.root
  closure : word u 1 = 0x401560
  lp : word u 9 = c.table.lp
  count : word u 5 = 1
  df : u[22] = c.args[22]
  controls : savedControls u = savedControls c.args

private theorem push (c : SiftCall) (room : Room 166 c.toCall) (arg : Args c) :
    ∃ u, (block 0 Fn.sift.b0 c.args c.mem []).blockStep image = .next
      (block 1 Fn.sift.b1 u (save c.toCall c.spills c.mem) []) ∧ Pushed c u := by
  have w (i : Slot) (nz : i ≠ 0) := room.write i nz
  rw [Thread.blockStep_enter lookup, Fn.sift.b0_eval]
  dsimp only
  simp only [image_code, writable_memStore_iff]
  erw [ite_eq_left (w 1 (by decide)), ite_eq_left (w 2 (by decide)), ite_eq_left (w 3 (by decide)),
    ite_eq_left (w 4 (by decide)), ite_eq_left (w 5 (by decide)), ite_eq_left (w 6 (by decide))]
  simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.sift.ir, Table.reduceGet?,
    Option.map_some, Thread.Outcome.ofOption_some]
  refine ⟨_, rfl, ⟨rfl, arg.root, arg.comparator, ?_, arg.width, arg.root, arg.context, rfl, rfl, rfl, rfl⟩⟩
  change ((BitVec.setWidth 64 ((word c.args 8).setWidth 32)).setWidth 32) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  exact arg.rank

theorem localSlot (c : SiftCall) (off i : Nat) (small : off + 8*i = 1016) :
    c.table.sp + BitVec.ofNat 64 off = c.rsp - BitVec.ofNat 64 (8*i) := by
  have eq := congrArg (BitVec.ofNat 64) small
  rw [BitVec.ofNat_add] at eq
  change c.rsp - 1016 + _ = _
  bv_omega

private theorem setup (c : SiftCall) (room : Room 166 c.toCall) {u : Regs} (p : Pushed c u) :
    ∃ w, (block 1 Fn.sift.b1 u (save c.toCall c.spills c.mem) []).blockStep image = .next
      (block 6 Fn.sift.b6 w c.entryMem []) ∧ AtGuard c.table c.root 1 w ∧
      w[22] = c.args[22] ∧ savedControls w = savedControls c.args := by
  have wr (i : Slot) (nz : i ≠ 0) := (save_kept c.toCall c.spills c.mem).writable (room.write i nz)
  have slotW (o : Nat) (i : Slot) (eq : o+8*i.val=1016) (nz : i ≠ 0) :
      Writable code (save c.toCall c.spills c.mem) (word u 4 + BitVec.ofNat 64 o) 8 := by
    rw [p.sp, localSlot c o i.val eq]; exact wr i nz
  rw [Thread.blockStep_enter lookup, Fn.sift.b1_eval]
  dsimp only
  simp only [image_code, writable_memStore_iff]
  erw [ite_eq_left (slotW 40 122 (by decide) (by decide)), ite_eq_left (slotW 16 125 (by decide) (by decide)),
    ite_eq_left (slotW 8 126 (by decide) (by decide)), ite_eq_left (slotW 32 123 (by decide) (by decide)),
    ite_eq_left (slotW 48 121 (by decide) (by decide)), ite_eq_left (slotW 24 124 (by decide) (by decide))]
  simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.sift.ir, Table.reduceGet?,
    Option.map_some, Thread.Outcome.ofOption_some]
  refine ⟨?_, ?next, ?post⟩
  case next =>
    unfold SiftCall.entryMem
    rw [save_append]
    have addr (o : Nat) (i : Slot) (eq : o+8*i.val=1016) :
        word u 4 + BitVec.ofNat 64 o = slot c.toCall i := p.sp ▸ localSlot c o i.val eq
    unfold word at addr
    have sp : u[4].get 64 = c.table.sp := p.sp
    have width : u[6].get 64 = 16 := p.width
    have head : u[7].get 64 = cell c.base c.root.root := p.argRoot
    have arg : u[1].get 64 = 0x401560 := p.closure
    have lp : u[9].get 64 = c.table.lp := p.lp
    erw [addr 40 122 (by decide), addr 16 125 (by decide), addr 8 126 (by decide),
      addr 32 123 (by decide), addr 48 121 (by decide), addr 24 124 (by decide), width, head, arg, lp]
    rfl
  case post => exact ⟨⟨p.rank, p.count, p.sp, p.head, p.cmp, rfl⟩, p.df, p.controls⟩

/-- Both entry blocks, including all twelve writes and the live System V register
values at the first iteration. -/
theorem enter (c : SiftCall) (room : Room 166 c.toCall) (args : Args c) :
    ∃ start w, Thread.enterFn image "sift" c.args c.mem [] = some start ∧
      StepsLe image 21 start (block 6 Fn.sift.b6 w c.entryMem []) ∧ AtGuard c.table c.root 1 w ∧
      w[22] = c.args[22] ∧ savedControls w = savedControls c.args := by
  obtain ⟨u, first, saved⟩ := push c room args
  obtain ⟨w, second, live, df, ctl⟩ := setup c room saved
  refine ⟨block 0 Fn.sift.b0 c.args c.mem [], w, ?_, ?_, live, df, ctl⟩
  · rw [Thread.enterFn_of_func lookup]; rfl
  · exact (StepsLe.blockAt lookup first (by decide : max 1 (Fn.sift.counts 0).length ≤ 11)).trans
      (StepsLe.blockAt lookup second (by decide : max 1 (Fn.sift.counts 1).length ≤ 10))

end ProvableZdr.Llama2c.Sift
