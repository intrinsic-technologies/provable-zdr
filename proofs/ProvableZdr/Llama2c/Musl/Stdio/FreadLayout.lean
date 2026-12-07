import ProvableZdr.Llama2c.Musl.Stdio.FreadCopy
import ProvableZdr.Llama2c.Musl.Stdio.FreadReturn
import ProvableZdr.Llama2c.Musl.Stdio.FgetsString

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Range names for the successful buffered branch, including the return
address at saved slot zero. The byte count is the clipped copy length. -/
inductive Region where
  | saved (i : Fin 7) | flag | count | call | mode | pos | endPos | dst | src
  deriving DecidableEq

def Region.range (c : Call) : Region → Range
  | .saved i => (slot c i,8)
  | .flag => (Fread.flag c,4)
  | .count => (lengthSlot c,8)
  | .call => (callSlot c,8)
  | .mode => (fp c+136,4)
  | .pos => (fp c+8,8)
  | .endPos => (fp c+16,8)
  | .dst => (Fread.dst c,(takeCount c).toNat)
  | .src => (first c,(takeCount c).toNat)

def regions (c : Call) (W : List Region) := W.map (Region.range c)

/-- Geometry of the live regions in the caller, expressed on its original
address space so it can be used after each individual memory store. -/
structure Layout (c : Call) (m : KernelData) : Prop where
  injective : AllInjective m
  read : ∀ a : Region, Readable m (a.range c).1 (a.range c).2
  dest : Writable code m (dst c) (takeCount c).toNat
  distinct : ∀ a b : Region, a ≠ b → NumDisjoint (a.range c) (b.range c)

theorem Layout.move {c m k W} (g : Layout c m) (fr : KeptBytes m k W) : Layout c k :=
  ⟨g.injective.of_space fr.space,fun a => fr.readable (g.read a),fr.writable g.dest,g.distinct⟩

theorem Layout.away {c m} (g : Layout c m) {a b} (ne : a ≠ b) :
    Apart m ((Region.range c a).1) (a.range c).2 (b.range c).1 (b.range c).2 :=
  g.injective.apart (g.read a).1 (g.read b).1 (g.distinct a b ne)

theorem Layout.load {c k m W} (g : Layout c k) (fr : KeptBytes k m (regions c W))
    (a : Region) (n : Nat) (width : n / 8 = (a.range c).2) (away : a ∉ W) :
    memLoad m (a.range c).1 n = memLoad k (a.range c).1 n := by
  apply fr.load (width ▸ (g.read a).1)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  rw [width]
  exact g.away (fun eq => away (eq ▸ hb))

theorem Layout.byte {c k m W} (g : Layout c k) (fr : KeptBytes k m (regions c W))
    {a : Region} (away : a ∉ W) {i : Nat} (hi : i < (a.range c).2) :
    memByte m ((a.range c).1+BitVec.ofNat 64 i) = memByte k ((a.range c).1+BitVec.ofNat 64 i) := by
  have low := (g.read a).1
  have addr := toNat_add_ofNat low hi
  apply fr.bytes _ (by omega)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  have apart := (g.away (a:=a) (b:=b) (fun eq => away (eq ▸ hb))).symm
  exact (apart.sub low (by omega) (by omega)).symm

abbrev savedRegions : List Region := [.saved 1,.saved 2,.saved 3,.saved 4,.saved 5,.saved 6]
abbrev initialRegions : List Region := savedRegions ++ [.flag,.mode]
abbrev copyRegions : List Region := [.count,.call,.dst]

theorem initialFrame (c : Call) : KeptBytes c.mem (marked c) (regions c initialRegions) :=
  (prepFrame c).trans (markFrame c)

theorem Layout.copyRoom {c} (g : Layout c c.mem) (e : Entry c) : CopyRoom c (marked c) := by
  have fr := initialFrame c
  have m := g.move fr
  refine ⟨m.injective,fr.writable (e.room.write 8 (by decide)),m.read .call,
    fr.writable (e.room.write 10 (by decide)),m.read .src,m.dest,m.distinct .src .dst (by decide),
    m.distinct .call .dst (by decide),?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact m.away (a:=.count) (b:=.src) (by decide)
  · obtain rfl := List.mem_singleton.mp hp; exact m.away (a:=.call) (b:=.src) (by decide)

theorem pushedExit {c} (e : Entry c) (ret : c.Returnable) : Fgets.ExitFrame c (Fgets.pushed c) := by
  refine ⟨fun i _ => (Fgets.pushed_frame c).readable (e.room.read i),?_,ret.2⟩
  intro i hi
  have nz : ∀ x ∈ Fgets.spills c, x.1 ≠ 0 := by
    intro x hx
    simp only [Fgets.spills,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have load := save_load c e.room i _ _ rfl nz
  have ne : i ≠ 10 := fun eq => by subst i; contradiction
  simpa only [Fgets.pushed,Fgets.allSpills,Fgets.spills,List.cons_append,List.nil_append,readSaved,ite_eq_right ne] using load

theorem Layout.exit {c k m W} (g : Layout c k) (fr : KeptBytes k m (regions c W))
    (f : Fgets.ExitFrame c k) (away : ∀ i, Region.saved i ∉ W) : Fgets.ExitFrame c m := by
  refine ⟨fun i hi => fr.readable (f.read i hi),?_,f.low⟩
  intro i hi
  exact (g.load fr (.saved ⟨i.val,by omega⟩) 64 rfl (away _)).trans (f.saved i hi)

end ProvableZdr.Llama2c.Musl.Stdio.Fread
