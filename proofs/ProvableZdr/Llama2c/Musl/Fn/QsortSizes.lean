import ProvableZdr.Llama2c.Musl.Fn.QsortChoose

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree Leonardo

private theorem nextNat {p : BitVec 64} {n : Nat} (low : p.toNat+8*(n+1) ≤ Memory.userLimit) :
    (p+8).toNat=p.toNat+8 := by
  rw [BitVec.toNat_add]
  change (p.toNat+8) % 2^64=p.toNat+8
  exact Nat.mod_eq_of_lt (by unfold Memory.userLimit at low; omega)

theorem wordRange (m : KernelData) (p : BitVec 64) (xs : List (BitVec 64))
    (low : p.toNat+8*xs.length ≤ Memory.userLimit) :
    KeptBytes m (writeWords m p xs) [(p,8*xs.length)] := by
  induction xs generalizing m p with
  | nil => exact KeptBytes.refl ..
  | cons x xs ih =>
    have h : p.toNat+8*(xs.length+1) ≤ Memory.userLimit := low
    have addr := nextNat h
    have total := (KeptBytes.refl m [(p,8*(xs.length+1))]).extend (KeptBytes.store m p x)
      (.head _) (Nat.le_refl _) (show p.toNat+8 ≤ p.toNat+8*(xs.length+1) by omega) h
    apply total.absorb (ih (memStore m p x) (p+8) (by omega))
    intro r hr
    rw [List.mem_singleton] at hr; subst r
    exact ⟨_,.head _,show p.toNat ≤ (p+8).toNat by omega,
      show (p+8).toNat+8*xs.length ≤ p.toNat+8*(xs.length+1) by omega,h⟩

theorem wordAt (m : KernelData) (p : BitVec 64) (xs : List (BitVec 64))
    (inj : AllInjective m) (wr : Writable code m p (8*xs.length)) (i : Nat) (hi : i<xs.length) :
    memLoad (writeWords m p xs) (p+BitVec.ofNat 64 (8*i)) 64=xs[i] := by
  induction xs generalizing p m i with
  | nil => contradiction
  | cons x xs ih =>
    have h : p.toNat+8*(xs.length+1) ≤ Memory.userLimit := wr.1
    have a := nextNat h
    have first := KeptBytes.store m p x
    have one : Writable code m p 8 := wr.sub (Nat.le_refl _) (by simp; omega)
    have rem : Writable code (memStore m p x) (p+8) (8*xs.length) :=
      first.writable (wr.sub (by omega) (by simp; omega))
    cases i with
    | zero =>
      change memLoad (writeWords (memStore m p x) (p+8) xs) (p+0) 64=x
      rw [show p+(0 : BitVec 64)=p from BitVec.add_zero p]
      apply Eq.trans _ (memLoad_memStore_kernel code m _ (by decide) (by decide) x one)
      apply (wordRange (memStore m p x) (p+8) xs rem.1).load_disj (AllInjective.of_space first.space inj) one.1
      intro r hr; rw [List.mem_singleton] at hr; subst r
      exact ⟨rem.1,Or.inl (show p.toNat+8 ≤ (p+8).toNat by omega)⟩
    | succ i =>
      have index : p+BitVec.ofNat 64 (8*(i+1))=(p+8)+BitVec.ofNat 64 (8*i) := by
        rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega
      rw [index]
      exact ih _ _ (AllInjective.of_space first.space inj) rem i (by simp only [List.length_cons] at hi; omega)

private theorem seededAt (m : KernelData) (p : BitVec 64) (wr : Writable code m p 16) (off : Nat) (small : off=0 ∨ off=8) :
    let initial := memStore m p (BitVec.ofNat 128 (16*2^64+16))
    memLoad initial (p+BitVec.ofNat 64 off) 64=16 := by
  let packed := BitVec.replicate 2 (16 : BitVec 64)
  have eq : BitVec.ofNat 128 (16*2^64+16)=packed := by decide +kernel
  rw [eq]
  let seed := memStore m p packed
  have value : memLoad seed p 128=packed := memLoad_memStore_kernel code m _ (by decide) (by decide) _ wr
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  change i<8 at hi
  have pos : off+i<16 := by omega
  have addr : p+BitVec.ofNat 64 off+BitVec.ofNat 64 i=p+BitVec.ofNat 64 (off+i) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr,←storedByte_memLoad seed p (off+i) (show off+i<128/8 from pos),value]
  change storedByte ((16 : BitVec 64).replicate 2) (off+i)=storedByte (16 : BitVec 64) i
  rw [storedByte_replicate _ (by decide) _ _ pos]
  congr 1; change (off+i) % 8=i; omega

def tableMem (t : Header) (m : KernelData) :=
  writeWords (memStore m (t.sp+64) (BitVec.ofNat 128 (16*2^64+16))) (t.sp+80) tailValues

/-- The actual SSE seed store and the twenty scalar stores establish all
22 size words, including the first word larger than the release array. -/
theorem sizeTable (t : Header) (m : KernelData) (rd : Readable m (t.sp+64) 176)
    (wr : Writable code m (t.sp+64) 176) (inj : AllInjective m) :
    Sizes t (tableMem t m) ∧ KeptBytes m (tableMem t m) [(t.sp+64,176)] := by
  let p := t.sp+64
  let packed := BitVec.ofNat 128 (16*2^64+16)
  let seeded := memStore m p packed
  let tail := t.sp+80
  have add : p+16=tail := by dsimp only [p,tail]; bv_omega
  have n16 : tail.toNat=p.toNat+16 := add ▸ toNat_add_ofNat wr.1 (by decide : 16<176)
  have len := release_count.1
  have head : Writable code m p 16 := wr.sub (Nat.le_refl _) (by dsimp only [p]; omega)
  have first := KeptBytes.store m p packed
  have tailSize : 8*tailValues.length=160 := by rw [len]
  have tailLow : tail.toNat+8*tailValues.length ≤ p.toNat+176 := by omega
  have low : p.toNat+176 ≤ Memory.userLimit := wr.1
  have tailWr : Writable code seeded tail (8*tailValues.length) := first.writable (wr.sub (show p.toNat ≤ tail.toNat by omega) tailLow)
  have second := wordRange seeded tail tailValues tailWr.1
  have frame := (KeptBytes.refl m [(p,176)]).extend first (.head _) (Nat.le_refl _) (show p.toNat+16 ≤ p.toNat+176 by omega) low
  have all_ := frame.absorb second (by intro r hr; rw [List.mem_singleton] at hr; subst r
                                       exact ⟨_,.head _,by dsimp only; omega,tailLow,low⟩)
  refine ⟨?_,all_⟩
  intro i hi
  have atI : (t.sizeSlot i).toNat=p.toNat+8*i := toNat_add_ofNat low (by omega : 8*i<176)
  have slotRead : Readable m (t.sizeSlot i) 8 := rd.sub (by change p.toNat ≤ _; omega) (by change _ ≤ p.toNat+176; omega)
  refine ⟨all_.readable slotRead,?_⟩
  cases i with
  | zero =>
    have kept := second.load_disj (AllInjective.of_space first.space inj) (n:=64) slotRead.1 (by
      intro r hr; rw [List.mem_singleton] at hr; subst r
      exact ⟨tailWr.1,Or.inl (show (t.sizeSlot 0).toNat+8 ≤ tail.toNat by omega)⟩)
    exact kept.trans (seededAt m p head 0 (Or.inl rfl))
  | succ i => cases i with
    | zero =>
      change (t.sizeSlot 1).toNat=p.toNat+8 at atI
      have kept := second.load_disj (AllInjective.of_space first.space inj) (n:=64) slotRead.1 (by
        intro r hr; rw [List.mem_singleton] at hr; subst r
        exact ⟨tailWr.1,Or.inl (show (t.sizeSlot 1).toNat+8 ≤ tail.toNat by omega)⟩)
      exact kept.trans (seededAt m p head 8 (Or.inr rfl))
    | succ j =>
      have jlt : j<tailValues.length := by omega
      have addr : t.sizeSlot (j+2)=tail+BitVec.ofNat 64 (8*j) := by
        change p+BitVec.ofNat 64 (8*(j+2))=_
        rw [Nat.mul_add,BitVec.ofNat_add,←add]; bv_omega
      rw [addr]
      have val := wordAt seeded tail tailValues (AllInjective.of_space first.space inj) tailWr j jlt
      apply val.trans
      simp [tailValues,SortTree.size,Leonardo.pair,List.getElem_map]

end ProvableZdr.Llama2c.Qsort
