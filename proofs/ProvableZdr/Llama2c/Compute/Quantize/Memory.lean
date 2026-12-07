import ProvableZdr.Llama2c.Compute.Forward.Buffer
import ProvableZdr.Llama2c.Musl.Libm.Roundf

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Addresses as seen after the register pushes and stack reservation in quantize. -/
structure Buffers where
  input : BitVec 64
  descriptor : BitVec 64
  q : BitVec 64
  scales : BitVec 64
  sp : BitVec 64
  count : Nat

noncomputable def groupSize (π : Placement) := π.pc Img.Fn.quantize.code 56 + 6 + (π.rel32 Img.Fn.quantize.code 4).signExtend 64
def Buffers.writes (b : Buffers) : List Range :=
  [(b.sp-12,12), (b.sp+8,4), (b.q,b.count), (b.scales,4*(b.count/64))]

structure MemoryPre (cm : CodeMap) (π : Placement) (m : KernelData) (b : Buffers) : Prop where
  dimension : b.count = 4096 ∨ b.count = 11008
  stackLo : 12 ≤ b.sp.toNat
  stackRead : Readable m (b.sp-12) 28
  stackWrite : Writable cm m (b.sp-12) 28
  input : Readable m b.input (4*b.count)
  q : Writable cm m b.q b.count
  scales : Writable cm m b.scales (4*(b.count/64))
  descriptor : Readable m b.descriptor 16
  qPtr : memLoad m b.descriptor 64 = b.q
  scalesPtr : memLoad m (b.descriptor+8) 64 = b.scales
  gsRead : Readable m (groupSize π) 4
  gs : memLoad m (groupSize π) 32 = 64
  descSep : ∀ w ∈ b.writes, NumDisjoint (b.descriptor,16) w
  gsSep : ∀ w ∈ b.writes, NumDisjoint (groupSize π,4) w
  qStack : NumDisjoint (b.sp-12,28) (b.q,b.count)
  scaleStack : NumDisjoint (b.sp-12,28) (b.scales,4*(b.count/64))
  injective : AllInjective m
  rounding : Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf") m
  continuation : (π.pc Img.Fn.quantize.code 53).toNat < Memory.userLimit

abbrev BodyMem (b : Buffers) (m m' : KernelData) := KeptBytes m m' b.writes

namespace MemoryPre

variable {cm : CodeMap} {π : Placement} {m m' : KernelData} {b : Buffers} (p : MemoryPre cm π m b)
include p

theorem sp20 : (b.sp+8).toNat = (b.sp-12).toNat+20 := by
  have addr : b.sp+8 = b.sp-12+BitVec.ofNat 64 20 := by bv_omega
  rw [addr]
  exact toNat_add_ofNat p.stackRead.1 (by decide : 20 < 28)

theorem low {w : Range} (h : w ∈ b.writes) : w.1.toNat + w.2 ≤ Memory.userLimit := by
  simp only [Buffers.writes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · have bound := p.stackRead.1; change (b.sp-12).toNat+12 ≤ _; omega
  · have bound := p.stackRead.1; change (b.sp+8).toNat+4 ≤ _; rw [p.sp20]; omega
  · exact p.q.1
  · exact p.scales.1

theorem lastGroup (frame : BodyMem b m m') : memLoad m' b.sp 64 = memLoad m b.sp 64 := by
  have lo := p.stackLo
  have base : (b.sp-12).toNat = b.sp.toNat-12 := rsp_sub_toNat (k := 12) lo
  have bound := p.stackRead.1
  apply frame.load_disj p.injective (by omega)
  intro w hw
  refine ⟨p.low hw,?_⟩
  have transfer {a n} (dis : NumDisjoint (b.sp-12,28) (a,n)) : NumDisjoint (b.sp,8) (a,n) := by
    change b.sp.toNat+8 ≤ a.toNat ∨ a.toNat+n ≤ b.sp.toNat
    rcases dis with ll|rr
    · dsimp only at ll; omega
    · dsimp only at rr; omega
  simp only [Buffers.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · apply Or.inr; change (b.sp-12).toNat+12 ≤ b.sp.toNat; omega
  · apply Or.inl; change b.sp.toNat+8 ≤ (b.sp+8).toNat; rw [p.sp20]; omega
  · exact transfer p.qStack
  · exact transfer p.scaleStack

theorem gsValue (frame : BodyMem b m m') : memLoad m' (groupSize π) 32 = 64 :=
  (frame.load_disj p.injective p.gsRead.1 (fun _ h => ⟨p.low h,p.gsSep _ h⟩)).trans p.gs

theorem descriptorRead {o n : Nat} (fit : Forward.Fits o n 16) (frame : BodyMem b m m') :
    Readable m' (b.descriptor + BitVec.ofNat 64 o) n := frame.readable (fit.read p.descriptor)

theorem qValue (frame : BodyMem b m m') : memLoad m' b.descriptor 64 = b.q := by
  apply Eq.trans _ p.qPtr
  have r : Readable m b.descriptor 8 := p.descriptor.sub (by omega) (by omega)
  apply frame.load_disj p.injective r.1
  intro w hw
  refine ⟨p.low hw,?_⟩
  unfold NumDisjoint
  rcases p.descSep w hw with x|x <;> dsimp only at x ⊢
  · exact Or.inl (by omega)
  · exact Or.inr x

theorem scalesValue (frame : BodyMem b m m') : memLoad m' (b.descriptor+8) 64 = b.scales := by
  apply Eq.trans _ p.scalesPtr
  have fit : Forward.Fits 8 8 16 := ⟨by decide, by decide⟩
  have r := fit.read p.descriptor
  have addr := toNat_add_ofNat p.descriptor.1 (by decide : 8 < 16)
  change (b.descriptor+8).toNat = _ at addr
  apply frame.load_disj p.injective r.1
  intro w hw
  refine ⟨p.low hw,?_⟩
  unfold NumDisjoint
  rcases p.descSep w hw with x|x <;> dsimp only at x ⊢
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem stackR (frame : BodyMem b m m') {o n : Nat} (fit : Forward.Fits o n 28) :
    Readable m' (b.sp-12+BitVec.ofNat 64 o) n := frame.readable (fit.read p.stackRead)

theorem stackW (frame : BodyMem b m m') {o n : Nat} (fit : Forward.Fits o n 28) :
    Writable cm m' (b.sp-12+BitVec.ofNat 64 o) n := frame.writable (fit.write p.stackWrite)

theorem extendStack (frame : BodyMem b m m') {newMem : KernelData} {o n : Nat} (fit : Forward.Fits o n 28)
    (step : KeptBytes m' newMem [(b.sp-12+BitVec.ofNat 64 o,n)])
    (within : o+n ≤ 12 ∨ (20 ≤ o ∧ o+n ≤ 24) := by decide) : BodyMem b m newMem := by
  have lim := fit.ending
  have pos := fit.positive
  have eq := toNat_add_ofNat p.stackWrite.1 (by omega : o < 28)
  have bound := p.stackWrite.1
  rcases within with early | late
  · apply frame.extend step (a := b.sp-12) (n := 12) (by simp [Buffers.writes]) <;> omega
  · have slot := p.sp20
    apply frame.extend step (a := b.sp+8) (n := 4) (by simp [Buffers.writes]) <;> omega

theorem extendQ (frame : BodyMem b m m') {newMem : KernelData} {i : Nat} (bound : i < b.count)
    (step : KeptBytes m' newMem [(b.q+BitVec.ofNat 64 i,1)]) : BodyMem b m newMem := by
  have eq := toNat_add_ofNat p.q.1 bound
  apply frame.extend step (a := b.q) (n := b.count) (by simp [Buffers.writes]) _ _ p.q.1 <;> omega

theorem extendScale (frame : BodyMem b m m') {newMem : KernelData} {g : Nat} (bound : g < b.count/64)
    (step : KeptBytes m' newMem [(b.scales+BitVec.ofNat 64 (4*g),4)]) : BodyMem b m newMem := by
  have eq := toNat_add_ofNat p.scales.1 (by omega : 4*g < 4*(b.count/64))
  apply frame.extend step (a := b.scales) (n := 4*(b.count/64)) (by simp [Buffers.writes]) _ _ p.scales.1 <;> omega

theorem roundingNow (frame : BodyMem b m m') : Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf") m' :=
  ⟨frame.readable p.rounding.at0,frame.readable p.rounding.at1,frame.readable p.rounding.at2,
    frame.readable p.rounding.at3,p.rounding.align3,frame.readable p.rounding.at4,frame.readable p.rounding.at5,
    frame.readable p.rounding.at6,p.rounding.align6⟩

end MemoryPre
end ProvableZdr.Llama2c.Compute.Quantize
