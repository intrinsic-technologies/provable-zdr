import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
abbrev dst (c : Call) := word c.args 7
abbrev addr (c : Call) (off : Nat) := dst c+BitVec.ofNat 64 off
abbrev writes (c : Call) : List Range := [(dst c,512)]
abbrev store (c : Call) (m : KernelData) (off : Nat) := memStore m (addr c off) (0 : BitVec 64)

structure Entry (c : Call) : Prop where
  ret : c.Returnable
  map : AllInjective c.mem
  df : c.args[22].get 1=0
  count : word c.args 2=512
  zero : word c.args 6=0
  writable : Writable Img.code c.mem (dst c) 512
  apart : NumDisjoint (c.rsp,8) (dst c,512)

structure Coverage (c : Call) (m : KernelData) (upto : Nat) : Prop where
  frame : KeptBytes c.mem m (writes c)
  bytes : ∀ j<512, j<upto ∨ 504≤j → memByte m (addr c j)=0

theorem storeFrame {c m off} (e : Entry c) (f : KeptBytes c.mem m (writes c)) (hi : off+8≤512) :
    KeptBytes c.mem (store c m off) (writes c) := by
  apply f.absorb (KeptBytes.store ..)
  intro s hs; obtain rfl := List.mem_singleton.mp hs
  have base := toNat_add_ofNat e.writable.1 (by omega : off<512)
  refine ⟨(dst c,512),List.mem_singleton_self _,?_,?_,e.writable.1⟩
  · change (dst c).toNat≤(dst c+BitVec.ofNat 64 off).toNat; omega
  · change (dst c+BitVec.ofNat 64 off).toNat+8≤(dst c).toNat+512; omega

theorem storeByte {c m off j} (e : Entry c) (f : KeptBytes c.mem m (writes c)) (hi : off+8≤512) (hj : j<512) :
    memByte (store c m off) (addr c j) = if off≤j ∧ j<off+8 then 0 else memByte m (addr c j) := by
  have w := f.writable ((⟨by decide,hi⟩ : Fits off 8 512).write e.writable)
  have p := toNat_add_ofNat e.writable.1 hj
  have q := toNat_add_ofNat e.writable.1 (by omega : off<512)
  split
  · rename_i hit
    have eq : addr c off+BitVec.ofNat 64 (j-off)=addr c j := by
      unfold addr; rw [BitVec.add_assoc,← BitVec.ofNat_add,show off+(j-off)=j by omega]
    have byte := memByte_memStore_kernel Img.code m (addr c off) (0 : BitVec 64) (by decide) w (j-off) (by change j-off<8; omega)
    rw [eq] at byte; exact byte.trans (by simp [storedByte])
  · rename_i miss
    apply memByte_memStore_apart_kernel m (0 : BitVec 64) (by change (dst c+BitVec.ofNat 64 j).toNat<_; have low := e.writable.1; omega)
    apply (e.map.of_space f.space).apart (hb:=w.1)
    · change (dst c+BitVec.ofNat 64 j).toNat+1≤_; have low := e.writable.1; omega
    · change (dst c+BitVec.ofNat 64 j).toNat+1≤(dst c+BitVec.ofNat 64 off).toNat ∨ (dst c+BitVec.ofNat 64 off).toNat+8≤(dst c+BitVec.ofNat 64 j).toNat
      omega

theorem tail {c} (e : Entry c) : Coverage c (store c c.mem 504) 0 := by
  have f := KeptBytes.refl c.mem (writes c)
  refine ⟨storeFrame e f (by decide),fun j hj covered => ?_⟩
  rw [storeByte e f (by decide) hj,ite_eq_left (by omega)]

theorem extend {c m upto} (e : Entry c) (p : Coverage c m upto) (hi : upto+8≤512) :
    Coverage c (store c m upto) (upto+8) := by
  refine ⟨storeFrame e p.frame hi,fun j hj covered => ?_⟩
  rw [storeByte e p.frame hi hj]
  split
  · rfl
  · exact p.bytes j hj (by omega)

theorem Coverage.shorten {c m p q} (h : Coverage c m p) (small : q≤p) : Coverage c m q :=
  ⟨h.frame,fun j hj inside => h.bytes j hj (by omega)⟩

theorem unalignedPrefix {c skip} (e : Entry c) (small : skip≤16) :
    Coverage c (store c (store c (store c c.mem 504) 0) 8) skip :=
  ((extend e (extend e (tail e) (by decide)) (by decide))).shorten small

/-- A final partial word lies in the eight bytes written before REP STOSQ. -/
theorem Coverage.complete {c m p} (h : Coverage c m p) (end_ : 504≤p) :
    ∀ j<512, memByte m (addr c j)=0 := fun j hj => h.bytes j hj (by omega)

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
