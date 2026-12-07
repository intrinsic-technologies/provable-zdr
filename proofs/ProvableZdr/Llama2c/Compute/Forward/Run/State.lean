import ProvableZdr.Llama2c.Compute.Forward.Entry.Fields
import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.Layer

namespace ProvableZdr.Llama2c.Compute.Forward.Run
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Projection (Outside)
set_option maxRecDepth 18000

/-- The fixed forward stack words live across all 32 layers. The layer
    counter and the re-spilled input descriptor are proved separately. -/
def permanent (c : Call) (pos : Nat) : List Slot :=
  [⟨40,32,127⟩,⟨48,64,16384⟩,⟨56,64,Entry.model c⟩,⟨76,32,BitVec.ofNat 32 pos⟩,
   ⟨88,32,BitVec.ofNat 32 (pos+1)⟩,⟨92,32,4096⟩,⟨120,64,128⟩,⟨136,32,4096⟩,
   ⟨140,32,1⟩,⟨152,64,BitVec.ofNat 64 (4*pos)⟩,⟨168,64,16384⟩,⟨216,64,4096⟩,
   ⟨224,64,Entry.model c+192⟩,⟨232,64,BitVec.ofNat 64 (pos*4096)⟩,
   ⟨240,64,512⟩,⟨248,64,44032⟩,⟨272,32,11008⟩]

def HasSlots (c : Call) (pos : Nat) (m : KernelData) :=
  ∀ slot∈permanent c pos, memLoad m (Entry.sp c+BitVec.ofNat 64 slot.off) slot.bits=slot.value

theorem slotsAtEntry {c pos m} (l : Entry.LayerLocals c pos m) : HasSlots c pos m := by
  intro t ht; simp only [permanent,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
  · exact l.bound
  · exact l.stride
  · exact l.model
  · exact l.position
  · exact l.count
  · exact l.dim
  · exact l.width
  · exact l.kvDim
  · exact l.groups
  · exact l.last
  · exact l.bytes
  · exact l.dim64
  · exact l.hiddenInput
  · exact l.kvPosition
  · exact l.headBytes
  · exact l.hiddenBytes
  · exact l.hidden


theorem fits {c pos} : ∀ s∈permanent c pos, Fits s.off (s.bits/8) 368 := by
  intro t ht; simp only [permanent,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t <;> constructor <;> dsimp only <;> decide

def Contained (small large : List Range) : Prop :=
  ∀ s∈small, ∃ b∈large, b.1.toNat≤s.1.toNat ∧ s.1.toNat+s.2≤b.1.toNat+b.2 ∧ b.1.toNat+b.2≤Memory.userLimit

structure Memory (c : Call) (m : KernelData) (pos layer : Nat) (allowed : List Range) : Prop where
  frame : KeptBytes c.mem m allowed
  abi : Return.Saved c m (Entry.sp c)
  slots : HasSlots c pos m
  ptr : memLoad m (Entry.sp c+112) 64=Entry.model c+176
  counter : memLoad m (Entry.sp c+176) 64=BitVec.ofNat 64 layer
  fields : ∀ i bits, Fits i (bits/8) 264 → memLoad m (Entry.model c+BitVec.ofNat 64 i) bits=memLoad c.mem (Entry.model c+BitVec.ofNat 64 i) bits

structure Registers (c : Call) (v : Regs) (pos layer : Nat) : Prop where
  sp : word v 4=Entry.sp c
  model : word v 7=Entry.model c
  residual : word v 14=Entry.x c
  position : word v 13=BitVec.ofNat 64 pos
  out : word v 3=memLoad c.mem (Entry.model c+144) 64
  stride : word v 5=4096
  index : word v 8=BitVec.ofNat 64 (layer*4096)
  bound : word v 9=4095
  width : word v 11=128
  divisor : AttentionNorm.scalar v=0x45800000
  df : v[22]=c.args[22]
  controls : savedControls v=savedControls c.args

theorem Registers.atEntry {c v pos} (r : Entry.ScanRegs c v pos) : Registers c v pos 0 :=
  ⟨r.sp,r.model,r.x,r.position,r.out,r.stride,r.index,r.bound,r.width,r.divisor,r.df,r.controls⟩

theorem Memory.atEntry {c v m pos token W} (p : Entry.CopyInput c pos token) (r : Entry.Started c v m pos token)
    (f : KeptBytes c.mem m (Entry.writes c pos)) (cover : Contained (Entry.writes c pos) W)
    (apart : Outside (Entry.model c,264) (Entry.writes c pos)) : Memory c m pos 0 W := by
  have l := r.locals (p.config.stack.ofSpace f.space)
  exact ⟨(KeptBytes.refl c.mem W).absorb f cover,r.saved,slotsAtEntry l,l.input,l.layer,
    fun _ _ fit => apart.field f p.injective p.config.read fit⟩

theorem modelAt {c v m pos layer W} (p : Memory c m pos layer W) (sp : word v 4=Entry.sp c) :
    Scores.model v m=Entry.model c := by
  unfold Scores.model; rw [sp]
  exact p.slots ⟨56,64,Entry.model c⟩ (by simp [permanent])

/-- Stack and transformer ranges the caller proves disjoint from a layer's
    writes. The descriptor and counter use their values from the actual code. -/
structure Preserves (c : Call) (pos : Nat) (writes allowed : List Range) : Prop where
  within : Contained writes allowed
  abi : Outside (Entry.sp c+312,56) writes
  slots : ∀ s∈permanent c pos, Outside (Slot.range (Entry.sp c) s) writes
  fields : Outside (Entry.model c,264) writes

theorem Memory.after {c m n pos layer next allowed written} (p : Memory c m pos layer allowed) (cfg : Entry.Config c)
    (inj : AllInjective c.mem) (f : KeptBytes m n written) (safe : Preserves c pos written allowed)
    (desc : memLoad n (Entry.sp c+112) 64=memLoad m (Entry.sp c+112) 64)
    (count : memLoad n (Entry.sp c+176) 64=BitVec.ofNat 64 next) : Memory c n pos next allowed := by
  have map := inj.of_space p.frame.space
  refine ⟨p.frame.absorb f safe.within,p.abi.kept f map safe.abi,?_,desc.trans p.ptr,count,?_⟩
  · intro s hs
    exact (f.load_disj (a:=Entry.sp c+BitVec.ofNat 64 s.off) (n:=s.bits) map ((fits s hs).read (p.frame.readable cfg.stack.read)).1 (safe.slots s hs)).trans (p.slots s hs)
  · intro i bits fit
    exact (safe.fields.field f map (p.frame.readable cfg.read) fit).trans (p.fields i bits fit)

end ProvableZdr.Llama2c.Compute.Forward.Run
