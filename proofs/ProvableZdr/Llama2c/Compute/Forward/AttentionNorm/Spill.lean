import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root.Slow
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image

def scalar (v : Regs) := (Value.get 128 v[26]).setWidth 32
def spill (v : Regs) (m : KernelData) :=
  let sp := word v 4
  memStore (memStore (memStore (memStore (memStore m (sp+32) ((word v 9).setWidth 32))
    (sp+24) ((word v 11).setWidth 32)) (sp+16) (word v 8)) (sp+8) (word v 10)) (sp+64) (scalar v)
def savedSlots (sp : BitVec 64) : List Range := [(sp+32,4),(sp+24,4),(sp+16,8),(sp+8,8),(sp+64,4)]
def writes (sp : BitVec 64) := savedSlots sp ++ [(sp-8,8)]

structure CallSpace (m : KernelData) (sp : BitVec 64) : Prop where
  stack : Musl.Fmt.Region m sp 68
  low : 8≤sp.toNat
  ret : Readable m (sp-8) 8
  push : Writable img.code m (sp-8) 8
  injective : AllInjective m

structure Saved (v : Regs) (n : KernelData) : Prop where
  ten : memLoad n (word v 4+8) 64=word v 10
  eight : memLoad n (word v 4+16) 64=word v 8
  eleven : memLoad n (word v 4+24) 32=(word v 11).setWidth 32
  nine : memLoad n (word v 4+32) 32=(word v 9).setWidth 32
  divisor : memLoad n (word v 4+64) 32=scalar v

theorem frame (v : Regs) (m : KernelData) : KeptBytes m (spill v m) (savedSlots (word v 4)) :=
  ((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

private theorem slotData {v m} (s : Musl.Fmt.Region m (word v 4) 68) : Saved v (spill v m) := by
  let sp := word v 4
  let low9 := (word v 9).setWidth 32
  let low11 := (word v 11).setWidth 32
  let s1 := s.store (sp+32) low9
  let s2 := s1.store (sp+24) low11
  let s3 := s2.store (sp+16) (word v 8)
  let s4 := s3.store (sp+8) (word v 10)
  have skip {k : KernelData} (st : Musl.Fmt.Region k sp 68) (i j : Nat) {r w : Nat} (val : BitVec w)
      (fr : Fits i (r/8) 68) (fw : Fits j (w/8) 68) (d : i+r/8≤j ∨ j+w/8≤i) :=
    st.load_store_apart i j (r:=r) val fr.ending fw.ending fr.positive fw.positive d
  have self {k : KernelData} (st : Musl.Fmt.Region k sp 68) (i : Nat) {w : Nat} (val : BitVec w)
      (mod : HMod.hMod w 8=0) (le : w≤128) (f : Fits i (w/8) 68) := st.load_store_self i mod le f.ending f.positive val
  constructor
  · apply Eq.trans (skip s4 8 64 (scalar v) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    exact self s3 8 (word v 10) (by decide) (by decide) ⟨by decide,by decide⟩
  · apply Eq.trans (skip s4 16 64 (scalar v) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s3 16 8 (word v 10) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    exact self s2 16 (word v 8) (by decide) (by decide) ⟨by decide,by decide⟩
  · apply Eq.trans (skip s4 24 64 (scalar v) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s3 24 8 (word v 10) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s2 24 16 (word v 8) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    exact self s1 24 low11 (by decide) (by decide) ⟨by decide,by decide⟩
  · apply Eq.trans (skip s4 32 64 (scalar v) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s3 32 8 (word v 10) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s2 32 16 (word v 8) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    apply Eq.trans (skip s1 32 24 low11 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide))
    exact self s 32 low9 (by decide) (by decide) ⟨by decide,by decide⟩
  · exact self s4 64 (scalar v) (by decide) (by decide) ⟨by decide,by decide⟩

/-- All five caller saves survive the pushed return word. The floating-point
    divisor is the low binary32 lane that MOVSS restores after sqrtf. -/
theorem saved {v m} (s : CallSpace m (word v 4)) (pc : BitVec 64) :
    Saved v (memStore (spill v m) (word v 4-8) pc) := by
  have base := slotData s.stack
  have f := frame v m
  have push := KeptBytes.store (spill v m) (word v 4-8) pc
  have below : (word v 4-8).toNat=(word v 4).toNat-8 := rsp_sub_toNat s.low
  have low := s.low
  have load (i bits : Nat) (fit : Fits i (bits/8) 68) :
      memLoad (memStore (spill v m) (word v 4-8) pc) (word v 4+BitVec.ofNat 64 i) bits=
        memLoad (spill v m) (word v 4+BitVec.ofNat 64 i) bits := by
    have addr := toNat_add_ofNat s.stack.low (by have := fit.positive; have := fit.ending; omega : i<68)
    apply push.load_disj (s.injective.of_space f.space) (fit.read s.stack.read).1
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    exact ⟨s.push.1,Or.inr (by change (word v 4-8).toNat+8≤(word v 4+BitVec.ofNat 64 i).toNat; omega)⟩
  exact ⟨(load 8 64 ⟨by decide,by decide⟩).trans base.ten,(load 16 64 ⟨by decide,by decide⟩).trans base.eight,
    (load 24 32 ⟨by decide,by decide⟩).trans base.eleven,(load 32 32 ⟨by decide,by decide⟩).trans base.nine,
    (load 64 32 ⟨by decide,by decide⟩).trans base.divisor⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
