import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Musl.Stdio.FileStores
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A single little-endian store at a byte offset within a musl FILE. -/
structure Store where
  off : Nat
  size : Nat
  value : BitVec (8 * size)

def Store.Fits (x : Store) : Prop := 0<x.size ∧ x.size≤16 ∧ x.off+x.size≤232

/-- Stores are listed from the most recent back to the earliest. -/
def applyStores (m : KernelData) (p : Ptr) : List Store → KernelData
  | [] => m
  | x :: xs => memStore (applyStores m p xs) (p+BitVec.ofNat 64 x.off) x.value

def Fits (xs : List Store) : Prop := ∀ x∈xs, x.Fits

theorem frame {m p} (f : FileAccess m p) (xs : List Store) (fits : Fits xs) :
    KeptBytes m (applyStores m p xs) [(p,232)] := by
  induction xs with
  | nil => exact KeptBytes.refl _ _
  | cons x xs ih =>
    have h := fits x (List.mem_cons_self ..)
    refine f.storeField (ih (fun y hy => fits y (List.mem_cons_of_mem _ hy))) x.off (8*x.size) x.value ?_ ?_
    · simpa using h.2.2
    · simpa using h.1

/-- A later store either supplies the whole requested field or leaves it alone.
A partial overlap has no result. The SSE callback pair supplies either half. -/
def lookup (off len : Nat) (old : BitVec (8*len)) : List Store → Option (BitVec (8*len))
  | [] => some old
  | x :: xs =>
    if x.off≤off ∧ off+len≤x.off+x.size then some (x.value.extractLsb' (8*(off-x.off)) (8*len))
    else if off+len≤x.off ∨ x.off+x.size≤off then lookup off len old xs else none

theorem read {m p off len wanted} (f : FileAccess m p) (lenPos : 0<len) (bound : off+len≤232)
    (xs : List Store) (fits : Fits xs)
    (hit : lookup off len (field m p off (8*len)) xs=some wanted) :
    field (applyStores m p xs) p off (8*len)=wanted := by
  induction xs with
  | nil => exact Option.some.inj hit
  | cons x xs ih =>
    have h := fits x (List.mem_cons_self ..)
    have tail : Fits xs := fun y hy => fits y (List.mem_cons_of_mem _ hy)
    have kept := frame f xs tail
    unfold lookup at hit
    split at hit
    next inside =>
      have wr := kept.writable (f.writeAt x.off x.size h.2.2 h.1)
      have val := memLoad_memStore_kernel code (applyStores m p xs) (p+BitVec.ofNat 64 x.off) (by simp : (8*x.size)%8=0)
        (by have := h.2.1; omega) x.value (by simpa using wr)
      have part := extractLsb'_memLoad (applyStores m p (x::xs)) (p+BitVec.ofNat 64 x.off) (n:=8*x.size)
        (8*(off-x.off)) (8*len) (by simp) (by simp) (by omega)
      have addr : p+BitVec.ofNat 64 x.off+BitVec.ofNat 64 (off-x.off)=p+BitVec.ofNat 64 off := by
        rw [BitVec.add_assoc,←BitVec.ofNat_add, Nat.add_sub_of_le inside.1]
      change memLoad (applyStores m p (x::xs)) (p+BitVec.ofNat 64 x.off) (8*x.size)=_ at val
      rw [val] at part
      simp only [Nat.mul_div_cancel_left _ (by decide : 0<8),addr] at part
      exact part.symm.trans (Option.some.inj hit)
    next outside =>
      split at hit
      next sep =>
        have apart := Apart.of_space' kept.space (f.apartAt off len x.off x.size bound h.2.2 lenPos h.1 sep)
        have left := memLoad_memStore_apart_kernel (applyStores m p xs) (a:=p+BitVec.ofNat 64 off) (b:=p+BitVec.ofNat 64 x.off) (n:=8*len) x.value
          (by simpa using (f.readAt off len bound lenPos).1) (by simpa using apart)
        exact left.trans (ih tail hit)
      next => contradiction

end ProvableZdr.Llama2c.Musl.Stdio.FileStores
