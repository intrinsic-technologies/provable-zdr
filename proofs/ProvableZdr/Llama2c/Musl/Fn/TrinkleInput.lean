import ProvableZdr.Llama2c.Musl.Fn.TrinkleStack

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- Array and token inputs before the first comparison. The table may include
earlier Leonardo trees which trinkle visits to the left of its initial root. -/
structure Data (c : TrinkleCall) : Prop where
  low : c.base.toNat+16*c.root.endIdx ≤ Memory.userLimit
  away : NumDisjoint (c.base,16*c.root.endIdx) (c.bottom,1384)
  element : ∀ i < c.root.endIdx, Bsearch.Operand c.mem (cell c.base i) (c.words i)
  read : ∀ i < c.root.endIdx, Readable c.mem (cell c.base i) 16
  write : ∀ i < c.root.endIdx, Writable code c.mem (cell c.base i) 16
  strings : ∀ i < c.root.endIdx, Apart c.mem (memLoad c.mem (cell c.base i) 64) ((c.words i).length+1) c.bottom 1384
  sizes : ∀ k ≤ 21, let a := c.lp+BitVec.ofNat 64 (8*k)
    Readable c.mem a 8 ∧ memLoad c.mem a 64=BitVec.ofNat 64 (16*size k) ∧ Apart c.mem a 8 c.bottom 1384
  short : ∀ i < c.root.endIdx, (c.words i).length ≤ c.maxLength

theorem Data.cellNat {c} (d : Data c) {i} (hi : i<c.root.endIdx) :
    (cell c.base i).toNat=c.base.toNat+16*i := toNat_add_ofNat d.low (by omega : 16*i<16*c.root.endIdx)

theorem Data.cellApart {c} (d : Data c) {i} (hi : i<c.root.endIdx) :
    NumDisjoint (cell c.base i,16) (c.bottom,1384) := by
  have addr := d.cellNat hi
  rcases d.away with lo | up
  · left; change (cell c.base i).toNat+16 ≤ c.bottom.toNat; change c.base.toNat+16*c.root.endIdx ≤ c.bottom.toNat at lo; omega
  · right; change c.bottom.toNat+1384 ≤ (cell c.base i).toNat; change c.bottom.toNat+1384 ≤ c.base.toNat at up; omega

theorem Data.separated {c} (d : Data c) (s : Stack c) {i} (hi : i<c.root.endIdx) :
    Bsearch.separated c.mem (cell c.base i) (c.words i) (c.bottom,1384) := by
  refine ⟨s.injective.apart (d.element i hi).ptr.1 s.read.1 ?_,d.strings i hi⟩
  rcases d.cellApart hi with a|b
  · left; change (cell c.base i).toNat+16 ≤ c.bottom.toNat at a
    change (cell c.base i).toNat+8 ≤ c.bottom.toNat; omega
  · exact Or.inr b

theorem TrinkleCall.entryFrame (c : TrinkleCall) : KeptBytes c.mem c.entryMem (ranges c.toCall (c.spills++c.locals)) := save_kept ..
theorem TrinkleCall.saved (c : TrinkleCall) (s : Stack c) (i : Slot) :
    memLoad c.entryMem (slot c.toCall i) 64=readSaved i (c.spills++c.locals) (memLoad c.mem (slot c.toCall i) 64) :=
  save_load _ s.room _ _ _ rfl c.positive

theorem Stack.beyondEntry {c} (s : Stack c) {p n} (d : Apart c.mem p n c.bottom 1384)
    {r} (member : r ∈ ranges c.toCall (c.spills++c.locals)) : Apart c.mem p n r.1 r.2 := by
  obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp member
  exact d.sub s.read.1 (s.slotInside i).1 (Nat.le_trans (s.slotInside i).2 (by omega))

theorem Stack.beyondSearch {c} (s : Stack c) {p n} (d : Apart c.mem p n c.bottom 1384)
    {r} (member : r ∈ c.table.writes) : Apart c.mem p n r.1 r.2 := by
  obtain ⟨i,rfl⟩ := Table.rangeOfMem member
  obtain ⟨addr,sz⟩ := s.scratchNat i
  apply d.sub s.read.1 <;> rw [addr] <;> have := i.inside <;> omega

private theorem localFixed (c : TrinkleCall) (s : Stack c) (o : Nat) (i : Slot) (x : BitVec 64)
    (atSlot : o+8*i.val=1048) (safe : ∀ a : Scratch, 312+o+8 ≤ a.byteOffset ∨ a.byteOffset+a.bytes ≤ 312+o)
    (stored : ∀ z, readSaved i (c.spills++c.locals) z=x) :
    Fixed c.table c.entryMem (c.table.sp+BitVec.ofNat 64 o) x := by
  rw [localSlot c o i atSlot]
  refine ⟨c.entryFrame.readable (s.room.read i),(c.saved s i).trans (stored _),?_⟩
  intro w hw; obtain ⟨a,rfl⟩ := Table.rangeOfMem hw
  apply Apart.of_space' c.entryFrame.space (s.injective.apart (s.room.read i).1 (s.scratchRead a).1 ?_)
  have ⟨addr,sz⟩ := s.scratchNat a
  have l := s.low; have b := s.bottomNat; have slotN := s.slotNat i
  change (slot c.toCall i).toNat+8 ≤ (c.table.range a).1.toNat ∨ (c.table.range a).1.toNat+(c.table.range a).2 ≤ (slot c.toCall i).toNat
  rcases safe a with lo|hi <;> omega

local macro "fixed_at" o:num i:num : tactic => `(tactic|
  exact localFixed _ (by assumption) $o $i _ (by decide)
    (by intro a; cases a <;> simp only [Scratch.byteOffset,Scratch.bytes] <;> omega) (by intros; rfl))

theorem initialLayout (c : TrinkleCall) (s : Stack c) (d : Data c) :
    Layout c.table c.entryMem ∧ memLoad c.entryMem (c.table.sp+8) 64=0 ∧
      memLoad c.entryMem (c.table.pathSlot 0) 64=cell c.base c.root.root := by
  have k := c.entryFrame
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,fun i => k.readable (s.scratchRead i),fun i => k.writable (s.scratchWrite i),
    fun a b ne => Apart.of_space' k.space (s.scratchApart a b ne),?_,?_,d.short⟩,?_,?_⟩
  · fixed_at 16 129
  · fixed_at 24 128
  · fixed_at 32 127
  · fixed_at 48 125
  · fixed_at 64 123
  · fixed_at 72 122
  · intro r limit
    obtain ⟨rd,val,apart⟩ := d.sizes r limit
    exact ⟨k.readable rd,(k.load (n:=64) rd.1 (fun _ h => s.beyondEntry apart h)).trans val,
      fun w hw => Apart.of_space' k.space (s.beyondSearch apart hw)⟩
  · intro i hi
    have sep := d.separated s hi
    exact (d.element i hi).kept k (fun _ h => ⟨s.beyondEntry sep.1 h,s.beyondEntry sep.2 h⟩)
  · intro i hi w hw
    have sep := d.separated s hi
    have ptr := k.load (n:=64) (d.element i hi).ptr.1 (fun _ h => s.beyondEntry sep.1 h)
    exact ⟨Apart.of_space' k.space (s.beyondSearch sep.1 hw),by
      change Apart c.entryMem (memLoad c.entryMem (cell c.base i) 64) _ _ _
      rw [ptr]; exact Apart.of_space' k.space (s.beyondSearch sep.2 hw)⟩
  · change memLoad _ (c.table.sp+BitVec.ofNat 64 8) 64=_
    rw [localSlot c 8 130 (by decide)]; exact c.saved s 130
  · have addr : c.table.pathSlot 0=c.table.sp+BitVec.ofNat 64 80 := BitVec.add_zero _
    rw [addr,localSlot c 80 121 (by decide)]; exact c.saved s 121

/-- From the public function entry to the exact epilogue selected by the search. -/
theorem toEpilogue (c : TrinkleCall) (s : Stack c) (d : Data c) (a : Args c) :
    ∃ start w last lastMask out repair v m, Thread.enterFn image "trinkle" c.args c.mem []=some start ∧
      StepsLe image (24+22*c.table.passBound) start (finishBlock repair v m []) ∧
      Reach ⟨w,c.entryMem,[]⟩ c.table out (22*c.table.passBound) v m (finishBlock repair v m []) ∧
      AtTree c.table last lastMask out.length v ∧ Counted c.table m out.length ∧
      Trace c.table c.root c.earlier c.trust [c.root.root] last out repair ∧
      last.endIdx ≤ c.root.endIdx ∧ out.Nodup ∧ (∀ i ∈ out, last.root ≤ i ∧ i < c.root.endIdx) ∧
      out.length ≤ 22 ∧ v[22]=c.args[22] ∧ savedControls v=savedControls c.args := by
  obtain ⟨start,w,entry,prologue,reg,df,ctrl⟩ := enter c s.room a
  obtain ⟨layout,high,slot⟩ := initialLayout c s d
  obtain ⟨last,mask,out,repair,v,m,run,live,count,tr,bound,unique,ranges,size⟩ :=
    fromRoot ⟨w,c.entryMem,[]⟩ c.table layout high slot a.forest reg
  exact ⟨start,w,last,mask,out,repair,v,m,entry,prologue.trans run.steps,run,live,count,tr,bound,
    unique,ranges,size,run.df.trans df,run.controls.trans ctrl⟩

end ProvableZdr.Llama2c.Trinkle
