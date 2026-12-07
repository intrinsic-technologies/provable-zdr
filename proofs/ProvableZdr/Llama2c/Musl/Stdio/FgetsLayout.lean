import ProvableZdr.Llama2c.Musl.Stdio.FgetsCopy

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

inductive Area where
  | dst | source | file | saved (i : Fin 12)
  deriving DecidableEq

def Area.base (c : Call) : Area → Ptr
  | .dst => dest c
  | .source => first
  | .file => stdin
  | .saved i => slot c i

def Area.size : Area → Nat
  | .dst => 512
  | .source => 510
  | .file => fileBytes
  | .saved _ => 8

/-- Captures the address-space geometry of the release caller. The
destination, the part of the stdin buffer scanned by fgets, the FILE and
the stack through memchr's deepest spill are disjoint mapped ranges. -/
structure LineRoom (c : Call) (m : KernelData) : Prop where
  nonnull : dest c ≠ 0
  inj : AllInjective m
  read : ∀ a : Area, Readable m (a.base c) a.size
  write : ∀ a : Area, Writable code m (a.base c) a.size
  distinct : ∀ a b : Area, a ≠ b → NumDisjoint (a.base c,a.size) (b.base c,b.size)

theorem LineRoom.ofSpace {c k m} (g : LineRoom c k) (view : Memory.space m = Memory.space k) : LineRoom c m := by
  refine ⟨g.nonnull,g.inj.of_space view,fun a => ⟨(g.read a).1,Accessible.of_space' view (g.read a).2⟩,?_,g.distinct⟩
  intro a
  have wr := g.write a
  exact ⟨wr.1,Accessible.of_space' view wr.2.1,fun i hi => Apart.of_space' view (wr.2.2 i hi)⟩

structure Slice where
  area : Area
  off : Nat
  len : Nat
  deriving DecidableEq

def Slice.ptr (c : Call) (a : Slice) := a.area.base c + BitVec.ofNat 64 a.off
def Slice.range (c : Call) (a : Slice) : Range := (a.ptr c,a.len)
abbrev Slice.valid (a : Slice) := 0 < a.len ∧ a.off+a.len ≤ a.area.size
abbrev Slice.separate (a b : Slice) := a.area ≠ b.area ∨ a.off+a.len ≤ b.off ∨ b.off+b.len ≤ a.off

theorem LineRoom.addr {c m} (g : LineRoom c m) {a : Slice} (ok : a.valid) :
    (a.ptr c).toNat = (a.area.base c).toNat + a.off := toNat_add_ofNat (g.read a.area).1 (by obtain ⟨_,_⟩ := ok; omega)

theorem LineRoom.rd {c m} (g : LineRoom c m) {a : Slice} (ok : a.valid) : Readable m (a.ptr c) a.len := by
  apply (g.read a.area).sub <;> rw [g.addr ok] <;> obtain ⟨_,_⟩ := ok <;> omega

theorem LineRoom.wr {c m} (g : LineRoom c m) {a : Slice} (ok : a.valid) : Writable code m (a.ptr c) a.len := by
  apply (g.write a.area).sub <;> rw [g.addr ok] <;> obtain ⟨_,_⟩ := ok <;> omega

theorem LineRoom.distance {c m} (g : LineRoom c m) {a b : Slice} (ha : a.valid) (hb : b.valid)
    (sep : a.separate b) : NumDisjoint (a.range c) (b.range c) := by
  change (a.ptr c).toNat+a.len ≤ (b.ptr c).toNat ∨ (b.ptr c).toNat+b.len ≤ (a.ptr c).toNat
  rw [g.addr ha,g.addr hb]
  by_cases eq : a.area = b.area
  · rw [eq]; rcases sep with ne|lt|lt <;> first | contradiction | omega
  · have h := g.distinct _ _ eq
    change (a.area.base c).toNat+a.area.size ≤ (b.area.base c).toNat ∨
      (b.area.base c).toNat+b.area.size ≤ (a.area.base c).toNat at h
    obtain ⟨_,_⟩ := ha; obtain ⟨_,_⟩ := hb; omega

theorem LineRoom.apart {c m} (g : LineRoom c m) {a b : Slice} (ha : a.valid) (hb : b.valid)
    (sep : a.separate b) : Apart m (a.ptr c) a.len (b.ptr c) b.len :=
  g.inj.apart (g.rd ha).1 (g.rd hb).1 (g.distance ha hb sep)

abbrev part (area : Area) (off len : Nat) : Slice := ⟨area,off,len⟩
abbrev cursorPos := part .file 8 8
abbrev cursorEnd := part .file 16 8
abbrev stack10 := part (.saved 10) 0 8
abbrev stack11 := part (.saved 11) 0 8
abbrev headDst := part .dst 0 1
abbrev srcRest (d : Nat) := part .source 0 (d+1)
abbrev dstRest (d : Nat) := part .dst 1 (d+1)
abbrev srcByte (i : Nat) := part .source i 1
abbrev dstByte (i : Nat) := part .dst i 1
abbrev nul (d : Nat) := part .dst (d+2) 1

theorem ptr10 (c : Call) : stack10.ptr c = scratch c := by change (c.rsp-80)+0=c.rsp-80; bv_omega
theorem ptr11 (c : Call) : stack11.ptr c = scratch c-8 := by
  change (c.rsp-88)+0=(c.rsp-80)-8; bv_omega

theorem LineRoom.scanRoom {c m d} (g : LineRoom c m) (fits : d ≤ 509) : ScanRoom c m (d+1) := by
  refine ⟨g.rd (a:=cursorPos) (by decide),g.rd (a:=cursorEnd) (by decide),?_,?_,?_,?_,?_,?_⟩
  · exact ptr10 c ▸ g.rd (a:=stack10) (by decide)
  · exact ptr10 c ▸ g.wr (a:=stack10) (by decide)
  · exact ptr11 c ▸ g.rd (a:=stack11) (by decide)
  · exact ptr11 c ▸ g.wr (a:=stack11) (by decide)
  · rw [← ptr11,← ptr10]; exact g.apart (a:=stack10) (b:=stack11) (by decide) (by decide) (.inl (by first | decide | intro h; cases h))
  · intro i hi; rw [← ptr11,← ptr10]
    have h : (srcByte i).valid := ⟨by change 0 < 1; decide,by change i+1 ≤ 510; omega⟩
    exact ⟨g.apart h (b:=stack10) (by decide) (.inl (by first | decide | intro h; cases h)),g.apart h (b:=stack11) (by decide) (.inl (by first | decide | intro h; cases h))⟩

theorem LineRoom.copyRoom {c m d} (g : LineRoom c m) (fits : d ≤ 509) : CopyRoom c m (d+1) := by
  have src : (srcRest d).valid := ⟨by dsimp; omega,by change 0+(d+1) ≤ 510; omega⟩
  have dst : (dstRest d).valid := ⟨by dsimp; omega,by change 1+(d+1) ≤ 512; omega⟩
  have ps : (srcRest d).ptr c = first := by simp [Slice.ptr,Area.base]
  have pd : (dstRest d).ptr c = dest c+1 := rfl
  have s := g.scanRoom fits
  refine ⟨g.inj,s.pos,s.read,s.write,ps ▸ g.rd src,pd ▸ g.wr dst,?_,?_,?_⟩
  · exact ps ▸ pd ▸ g.distance src dst (.inl (by first | decide | intro h; cases h))
  · exact ptr10 c ▸ pd ▸ g.distance (a:=stack10) (by decide) dst (.inl (by first | decide | intro h; cases h))
  · exact ps ▸ ptr10 c ▸ g.distance src (b:=stack10) (by decide) (.inl (by first | decide | intro h; cases h))

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
