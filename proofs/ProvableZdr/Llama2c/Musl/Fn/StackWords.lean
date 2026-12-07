import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.StackWords

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img

/-- Index i denotes the eight-byte slot at RSP - 8i. Zero denotes the original
return address. Writes at positive indices may overlap existing scratch. -/
def slot {n : Nat} (c : Call) (i : Fin (n+1)) : BitVec 64 := c.rsp - BitVec.ofNat 64 (8*i.val)

def ranges {n : Nat} (c : Call) (xs : List (Fin (n+1) × BitVec 64)) : List Range := xs.map (fun x => (slot c x.1,8))

structure Room (n : Nat) (c : Call) : Prop where
  read : ∀ i : Fin (n+1), Readable c.mem (slot c i) 8
  write : ∀ i : Fin (n+1), i ≠ 0 → Writable code c.mem (slot c i) 8
  apart : ∀ i j : Fin (n+1), i ≠ j → Apart c.mem (slot c i) 8 (slot c j) 8

def save {n : Nat} (c : Call) : List (Fin (n+1) × BitVec 64) → KernelData → KernelData
  | [], m => m
  | (i,x)::xs, m => save c xs (memStore m (slot c i) x)

theorem save_append {n : Nat} (c : Call) (xs ys : List (Fin (n+1) × BitVec 64)) (m : KernelData) :
    save c (xs ++ ys) m = save c ys (save c xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih _

def readSaved {n : Nat} (i : Fin (n+1)) : List (Fin (n+1) × BitVec 64) → BitVec 64 → BitVec 64
  | [], initial => initial
  | (j,x)::xs, initial => readSaved i xs (if i = j then x else initial)

theorem save_kept {n : Nat} (c : Call) (xs : List (Fin (n+1) × BitVec 64)) (m : KernelData) :
    KeptBytes m (save c xs m) (ranges c xs) := by
  induction xs generalizing m with
  | nil => exact KeptBytes.refl _ _
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    exact (KeptBytes.store m (slot c i) x).trans (ih _)

theorem save_load {n : Nat} (c : Call) (room : Room n c) (i : Fin (n+1)) (xs : List (Fin (n+1) × BitVec 64)) (m : KernelData)
    (space : Memory.space m = Memory.space c.mem) (ok : ∀ pair ∈ xs, pair.1 ≠ 0) :
    memLoad (save c xs m) (slot c i) 64 = readSaved i xs (memLoad m (slot c i) 64) := by
  induction xs generalizing m with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨j,x⟩ := pair
    simp only [save, readSaved]
    rw [ih _ ((space_memStore ..).trans space) (fun pair h => ok pair (List.mem_cons_of_mem _ h))]
    congr 1
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl]
      have wr := room.write i (ok (i,x) (List.mem_cons_self))
      exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ ⟨wr.1,
        Accessible.of_space' space wr.2.1, fun p hp => Apart.of_space' space (wr.2.2 p hp)⟩
    · rw [ite_eq_right eq]
      exact memLoad_memStore_apart_kernel m x (room.read i).1 (Apart.of_space' space (room.apart i j eq))

end ProvableZdr.Llama2c.StackWords
