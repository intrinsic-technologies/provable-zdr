import ProvableZdr.Llama2c.Musl.Stdio.FgetsLayout

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def sliceRanges (c : Call) (W : List Slice) := W.map (Slice.range c)

theorem LineRoom.load {c k m W} (g : LineRoom c k) (kept : KeptBytes k m (sliceRanges c W))
    {a : Slice} {bits} (valid : a.valid) (len : a.len = bits/8)
    (away : ∀ b ∈ W, b.valid ∧ a.separate b) : memLoad m (a.ptr c) bits = memLoad k (a.ptr c) bits := by
  apply kept.load (len ▸ (g.rd valid).1)
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨good,apart⟩ := away b hb
  exact len ▸ g.apart valid good apart

theorem LineRoom.exit {c k m W} (g : LineRoom c k) (kept : KeptBytes k m (sliceRanges c W)) (f : ExitFrame c k)
    (away : ∀ i : Slot, i.val ≤ 6 → ∀ b ∈ W, b.valid ∧ b.area ≠ .saved ⟨i.val,by have := i.isLt; omega⟩) :
    ExitFrame c m := by
  refine f.kept kept (fun i hi r hr => ?_)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨good,ne⟩ := away i hi b hb
  let atSlot := part (.saved ⟨i.val,by have := i.isLt; omega⟩) 0 8
  have valid : atSlot.valid := by change 0 < 8 ∧ 0+8 ≤ 8; decide
  have sep := g.apart valid good (.inl (Ne.symm ne))
  change Apart k (slot c i) 8 (b.ptr c) b.len
  change Apart k (slot c i+0) 8 (b.ptr c) b.len at sep
  exact (show slot c i+(0 : Ptr) = slot c i by bv_omega) ▸ sep

theorem Window.keep {c k m W tail} (win : Window k tail) (g : LineRoom c k)
    (kept : KeptBytes k m (sliceRanges c W)) (fits : tail.length ≤ 509)
    (away : ∀ b ∈ W, b.valid ∧ b.area ≠ .file ∧ b.area ≠ .source) : Window m tail := by
  have p := g.load kept (a:=cursorPos) (bits:=64) (by decide) rfl (fun b hb => ⟨(away b hb).1,.inl (Ne.symm (away b hb).2.1)⟩)
  have e := g.load kept (a:=cursorEnd) (bits:=64) (by decide) rfl (fun b hb => ⟨(away b hb).1,.inl (Ne.symm (away b hb).2.1)⟩)
  refine ⟨p.trans win.pos,e.trans win.last,kept.readable win.readable,?_⟩
  intro i hi
  have bound : i < tail.length+1 := by simpa using hi
  have valid : (srcByte i).valid := ⟨by change 0<1; decide,by change i+1 ≤ 510; omega⟩
  exact (g.load kept valid (bits:=8) rfl (fun b hb => ⟨(away b hb).1,.inl (Ne.symm (away b hb).2.2)⟩)).trans (win.bytes i hi)

abbrev preWrites (d : Nat) := [headDst,stack10,stack11,stack10,dstRest d]
abbrev postWrites (d : Nat) := [cursorPos,nul d]
abbrev lineWrites (c : Call) (d : Nat) := sliceRanges c (preWrites d ++ postWrites d)

theorem preValid {d} (fits : d ≤ 509) : ∀ b ∈ preWrites d, b.valid ∧ b.area ≠ .file ∧ b.area ≠ .source := by
  intro b hb
  simp only [preWrites,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;>
    simp [Slice.valid,Area.size] <;> omega

theorem preStage {d c k m} (f : ExitFrame c k) (g : LineRoom c k) (fits : d ≤ 509)
    (kept : KeptBytes k m (sliceRanges c (preWrites d))) : ExitFrame c m := by
  apply g.exit kept f
  intro i hi b hb
  refine ⟨(preValid fits b hb).1,?_⟩
  simp only [preWrites,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> intro eq <;> simp [Area.saved.injEq,Fin.ext_iff] at eq <;> omega

theorem nulPtr (c : Call) (d : Nat) : (nul d).ptr c = dest c+1+BitVec.ofNat 64 (d+1) := by
  change dest c+BitVec.ofNat 64 (d+2)=_; rw [BitVec.ofNat_add,BitVec.ofNat_add]; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
