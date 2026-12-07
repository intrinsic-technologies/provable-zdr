import ProvableZdr.Gate.Contracts.Boot.Literal
import ProvableZdr.Gate.Contracts.Boot.NsmOpen

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem copy_terminated {sp : AddressSpace} {back : BackingStore} {start : Nat}
    (xs : List UInt8) (nonempty : xs ≠ []) (bounded : xs.length < pathMax)
    (nonzero : 0 ∉ xs)
    (bytes : (sp.readPrefix back .read start (xs ++ [0]).length).bytes = xs ++ [0]) :
    copyPath sp back start = .copied xs := by
  have per := (Crypto.readPrefix_bytes (xs ++ [0]) start).mp bytes
  have walk {f : Nat → Nat → List UInt8 → CopyStringResult}
      (next : ∀ n i acc, f (n+1) i acc =
        (if !AddressSpace.isUserAddress (start+i) then .error .badAddress else
         match sp.readByte? back .read (start+i) with
         | none => .error .badAddress
         | some b => if b = 0 then .copied acc.reverse else f n (i+1) (b::acc))) :
      f pathMax 0 [] = .copied xs := by
    suffices loop : ∀ (ys acc : List UInt8) (n off : Nat), ys.length < n → 0 ∉ ys →
        (∀ i : Fin (ys ++ [0]).length, AddressSpace.isUserAddress (start + (off+i.val)) = true ∧
          sp.readByte? back .read (start + (off+i.val)) = some (ys ++ [0])[i]) →
        f n off acc = .copied (acc.reverse ++ ys) by
      simpa using loop xs [] pathMax 0 bounded nonzero (by simpa using per)
    intro ys
    induction ys with
    | nil =>
      intro acc n off bound _ reads
      cases n with
      | zero => contradiction
      | succ n =>
        have read := reads ⟨0, by simp⟩
        simp only [List.nil_append, Nat.add_zero] at read
        rw [next]
        simp [read.1,read.2]
    | cons y ys ih =>
      intro acc n off bound nonzero reads
      cases n with
      | zero => contradiction
      | succ n =>
        have read := reads ⟨0, by simp⟩
        simp only [List.cons_append, Nat.add_zero] at read
        have nz : y ≠ 0 := fun eq => nonzero (eq ▸ List.mem_cons_self)
        rw [next]
        simp only [read.1, read.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have tail := ih (y :: acc) n (off+1) (by simpa using bound)
          (fun mem => nonzero (List.mem_cons_of_mem _ mem)) (fun i => by
            simpa [Nat.add_assoc, Nat.add_comm 1] using reads (Fin.succ i))
        simpa [List.append_assoc, nz] using tail
  have copied : copyString sp back start pathMax = .copied xs := by
    unfold copyString
    apply walk
    intros; rfl
  cases xs with
  | nil => contradiction
  | cons => simp [copyPath,copied]

end ProvableZdr.Gate.Proof.Boot
