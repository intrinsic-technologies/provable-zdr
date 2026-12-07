import ProvableZdr.Llama2c.Musl.Fn.SiftStack

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- Caller-owned table, strings and Leonardo words. The table is an ordinary
16-byte TokenIndex array; its physical separation from stack follows from injectivity. -/
structure Data (c : SiftCall) : Prop where
  rank : c.root.rank ≤ 21
  low : c.base.toNat + 16*c.root.endIdx ≤ Memory.userLimit
  away : NumDisjoint (c.base,16*c.root.endIdx) (c.bottom,1336)
  element : ∀ i, c.root.start ≤ i → i < c.root.endIdx →
    Bsearch.Operand c.mem (cell c.base i) (c.words i)
  read : ∀ i, c.root.start ≤ i → i < c.root.endIdx → Readable c.mem (cell c.base i) 16
  write : ∀ i, c.root.start ≤ i → i < c.root.endIdx → Writable code c.mem (cell c.base i) 16
  strings : ∀ i, c.root.start ≤ i → i < c.root.endIdx →
    Apart c.mem (memLoad c.mem (cell c.base i) 64) ((c.words i).length+1) c.bottom 1336
  leonardo : ∀ r, r ≤ 21 → let p := c.table.lp+BitVec.ofNat 64 (8*r)
    Readable c.mem p 8 ∧ memLoad c.mem p 64 = BitVec.ofNat 64 (16*size r) ∧ Apart c.mem p 8 c.bottom 1336

theorem Data.cellNat {c} (data : Data c) {i} (hi : i < c.root.endIdx) :
    (cell c.base i).toNat = c.base.toNat+16*i :=
  toNat_add_ofNat data.low (by omega : 16*i < 16*c.root.endIdx)

theorem Data.cellApart {c} (data : Data c) {i} (hi : i < c.root.endIdx) :
    NumDisjoint (cell c.base i,16) (c.bottom,1336) := by
  have addr := data.cellNat hi
  obtain before | after := data.away
  · exact Or.inl (by change (cell c.base i).toNat+16 ≤ c.bottom.toNat;
                       change c.base.toNat+16*c.root.endIdx ≤ c.bottom.toNat at before; omega)
  · exact Or.inr (by change c.bottom.toNat+1336 ≤ (cell c.base i).toNat;
                       change c.bottom.toNat+1336 ≤ c.base.toNat at after; omega)

theorem Data.separated {c} (data : Data c) (stack : Stack c) {i} (lo : c.root.start ≤ i) (hi : i < c.root.endIdx) :
    Bsearch.separated c.mem (cell c.base i) (c.words i) (c.bottom,1336) := by
  have sep := data.cellApart hi
  have read := (data.element i lo hi).ptr
  refine ⟨stack.injective.apart read.1 stack.read.1 ?_, data.strings i lo hi⟩
  rcases sep with before | after
  · exact Or.inl (by change (cell c.base i).toNat + 8 ≤ c.bottom.toNat;
                       change (cell c.base i).toNat + 16 ≤ c.bottom.toNat at before; omega)
  · exact Or.inr after

theorem SiftCall.saved (c : SiftCall) (room : Room 166 c.toCall) (i : Slot) :
    memLoad c.entryMem (slot c.toCall i) 64 =
      readSaved i (c.spills ++ c.locals) (memLoad c.mem (slot c.toCall i) 64) := by
  apply save_load _ room _ _ c.mem rfl
  intro pair member
  simp only [SiftCall.spills, SiftCall.locals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

private theorem storedLocal (c : SiftCall) (room : Room 166 c.toCall) (i : Slot) (o : Nat) (v : BitVec 64)
    (offset : o+8*i.val = 1016) (protected_ : 121 < i.val ∧ i.val < 128)
    (val : ∀ x, readSaved i (c.spills ++ c.locals) x = v) :
    ProtectedWord c.table c.entryMem (c.table.sp+BitVec.ofNat 64 o) v := by
  rw [localSlot c o i offset]
  change ProtectedWord _ _ (slot c.toCall i) _
  refine ⟨c.enter_kept.readable (room.read i), (c.saved room i).trans (val _), ?_⟩
  intro s
  rw [scratch_slot]
  apply Apart.of_space' c.enter_kept.space (room.apart _ _ ?_)
  intro eq
  have id := congrArg Fin.val eq
  rcases scratch_index_bounds s with h | h <;> omega

private theorem separatedSlot {c : SiftCall} (stack : Stack c) {p n} (sep : Apart c.mem p n c.bottom 1336)
    (s : Scratch) : Apart c.mem p n (c.table.scratch s) 8 := by
  rw [scratch_slot]; exact stack.away sep _

theorem initialLayout (c : SiftCall) (stack : Stack c) (data : Data c) :
    Layout c.table c.entryMem ∧ memLoad c.entryMem (c.table.sp+48) 64 = cell c.base c.root.root := by
  have room := stack.room
  have k := c.enter_kept
  have away {p n} (sep : Apart c.mem p n c.bottom 1336) :
      ∀ r ∈ ranges c.toCall (c.spills ++ c.locals), Apart c.mem p n r.1 r.2 := by
    intro r hr
    obtain ⟨i,rfl⟩ := c.range_slot hr
    exact stack.away sep i
  have arrayPtr : ∀ x, readSaved (124 : Slot) (c.spills ++ c.locals) x = c.table.sp+48 := by
    intro x
    exact (localSlot c 48 121 (by decide)).symm
  refine ⟨⟨data.rank, storedLocal c room 126 8 _ (by decide) (by decide) (by intros; rfl),
      storedLocal c room 125 16 _ (by decide) (by decide) (by intros; rfl),
      storedLocal c room 124 24 _ (by decide) (by decide) arrayPtr,
      storedLocal c room 123 32 _ (by decide) (by decide) (by intros; rfl),
      storedLocal c room 122 40 _ (by decide) (by decide) (by intros; rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r small
    obtain ⟨rd, val, sep⟩ := data.leonardo r small
    exact ⟨k.readable rd, (k.load (n := 64) rd.1 (away sep)).trans val,
      fun s => Apart.of_space' k.space (separatedSlot stack sep s)⟩
  · intro s; rw [scratch_slot]; exact k.readable (room.read _)
  · intro s; rw [scratch_slot]
    apply k.writable (room.write _ ?_)
    intro eq
    have id := congrArg Fin.val eq
    change (scratchIndex s).val = 0 at id
    rcases scratch_index_bounds s with a | a <;> omega
  · intro i j ne; rw [scratch_slot, scratch_slot]
    exact Apart.of_space' k.space (room.apart _ _ (fun h => ne (scratchIndex_inj h)))
  · intro i lo hi
    have sep := data.separated stack lo hi
    exact (data.element i lo hi).kept k (fun r hr => ⟨away sep.1 r hr, away sep.2 r hr⟩)
  · intro i lo hi s
    have sep := data.separated stack lo hi
    have same := k.load (n := 64) (data.element i lo hi).ptr.1 (away sep.1)
    exact ⟨Apart.of_space' k.space (separatedSlot stack sep.1 s),
      by change Apart c.entryMem (memLoad c.entryMem (cell c.base i) 64) _ _ _
         rw [same]; exact Apart.of_space' k.space (separatedSlot stack sep.2 s)⟩
  · change memLoad _ (c.table.sp + BitVec.ofNat 64 48) 64 = _
    rw [localSlot c 48 121 (by decide)]
    exact c.saved room 121

/-- From the function entry to the call of cycle, with the actual saved registers,
initial locals and recorded path established from caller memory. -/
theorem toCycle (c : SiftCall) (args : Args c) (stack : Stack c) (data : Data c) :
    ∃ start guardRegs last path v m, Thread.enterFn image "sift" c.args c.mem [] = some start ∧
      StepsLe image (21 + 22*c.table.iterationBound) start (block 11 Fn.sift.b11 v m []) ∧
      Progress ⟨guardRegs,c.entryMem,[]⟩ c.table path (22*c.table.iterationBound) v m
        (block 11 Fn.sift.b11 v m []) ∧ AtCycle c.table path.length v ∧ Path c.root last path ∧
      Descent c.table c.root last ∧ v[22] = c.args[22] ∧ savedControls v = savedControls c.args := by
  obtain ⟨start, w, ent, opening, regs, df, ctrl⟩ := enter c stack.room args
  obtain ⟨layout, first⟩ := initialLayout c stack data
  obtain ⟨last, path, v, m, run, count, p, decisions, _, _⟩ :=
    fromRoot ⟨w,c.entryMem,[]⟩ layout regs first
  exact ⟨start,w,last,path,v,m,ent,opening.trans run.steps,run,count,p,decisions,
    run.df.trans df,run.controls.trans ctrl⟩

end ProvableZdr.Llama2c.Sift
