import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentBuffer

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra

/-- The release strings fit in the first eight bytes probed by the native string checker. -/
structure ShortString (k : KernelData) (sp : AddressSpace) (a : Nat) (xs : List UInt8) : Prop where
  buffer : KernelBuffer k sp a (xs++[0])
  nonzero : 0 ∉ xs
  short : xs.length < 8
  word : VM.AccessOk k .read a 8

private theorem prefix_contains {sp : AddressSpace} {bs : BackingStore} (xs : List UInt8) (a n : Nat)
    (enough : xs.length ≤ n) (low : a+xs.length ≤ AddressSpace.userAddressLimit)
    (bytes : ∀ i (h : i < xs.length), sp.readByte? bs .read (a+i) = some xs[i]) :
    ∃ tail, (sp.readPrefix bs .read a n).bytes = xs ++ tail := by
  induction xs generalizing a n with
  | nil => exact ⟨_,rfl⟩
  | cons b xs ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have hd := bytes 0 (by simp)
      change sp.readByte? bs .read (a+0) = some b at hd
      rw [Nat.add_zero] at hd
      have user : AddressSpace.isUserAddress a = true := decide_eq_true (by simp at low; omega)
      obtain ⟨tail,rest⟩ := ih (a+1) n (by simpa using enough) (by simp at low; omega) (by
        intro i hi
        have cell := bytes (i+1) (by simpa using hi)
        change sp.readByte? bs .read (a+(i+1)) = some xs[i] at cell
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using cell)
      exact ⟨tail,by simp [AddressSpace.readPrefix,user,hd,rest]⟩

private theorem first_nul (xs more : List UInt8) (clean : 0 ∉ xs) :
    (xs ++ 0 :: more).idxOf? 0 = some xs.length := by
  induction xs with
  | nil => simp [List.idxOf?_cons]
  | cons x xs ih =>
    have ne : (0 : UInt8) ≠ x := fun eq => clean (eq ▸ List.mem_cons_self)
    simp only [List.cons_append,List.idxOf?_cons]
    simp [Ne.symm ne,ih (fun h => clean (List.mem_cons_of_mem _ h))]

theorem ShortString.checked {k sp a xs} (str : ShortString k sp a xs) (c : Context) (kernel : c.kernel = k)
    (n : Nat) (room : 8 ≤ n) : (checkUserString a n).run c = .ok ((),c) := by
  subst k
  have hsmall := str.short
  obtain ⟨tail,range⟩ := prefix_contains (xs++[0]) a n (by simp; omega) str.buffer.bound str.buffer.byte
  have nul : (sp.readPrefix c.kernel.backing .read a n).bytes.idxOf? 0 = some xs.length := by
    rw [range,List.append_assoc]; exact first_nul xs tail str.nonzero
  have cur := str.buffer.space
  cases task : c.kernel.currentTask? with
  | none => simp [KernelData.currentSpace?,task] at cur
  | some t =>
    have vm : c.kernel.space? t.space = some sp := by simpa [KernelData.currentSpace?,task] using cur
    have ⟨no,grows⟩ := str.word t task
    have passed := VM.checkUserAccessFor_run_of_ok t .read a 8 c no grows
    simp only [checkUserAccessFor,StateT.run_bind,StateT.run_get,pure_bind,no,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte] at passed
    have size : 8*(xs.length/8+1) = 8 := by rw [Nat.div_eq_of_lt hsmall]
    simpa only [checkUserString,StateT.run_bind,StateT.run_get,pure_bind,task,vm,nul,size,ite_eq_left room] using passed

private abbrev copyLoop := privconst% LinuxUser.Syscalls.Files.PathCopy LinuxUser.Syscalls.Files.copyStringLoop

theorem ShortString.copied {k sp a xs} (str : ShortString k sp a xs) (n : Nat) (room : xs.length < n) :
    Files.copyString sp k.backing a n = .copied xs := by
  have go (ys : List UInt8) (off fuel : Nat) (acc : List UInt8)
      (size : ys.length < fuel) (low : a+off+(ys++[0]).length ≤ AddressSpace.userAddressLimit)
      (clean : 0 ∉ ys) (read : ∀ i (hi : i < (ys++[0]).length),
        sp.readByte? k.backing .read (a+(off+i)) = some (ys++[0])[i]) :
      copyLoop sp k.backing a fuel off acc = .copied (acc.reverse ++ ys) := by
    induction ys generalizing off fuel acc with
    | nil =>
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        have byte := read 0 (by decide)
        simp only [Nat.add_zero] at byte
        have user : AddressSpace.isUserAddress (a+off) = true := decide_eq_true (by simp at low; omega)
        change (if !AddressSpace.isUserAddress (a+off) then _ else match sp.readByte? k.backing .read (a+off) with
          | none => _ | some b => if b = 0 then Files.CopyStringResult.copied acc.reverse else _) = _
        simp [user,byte]
    | cons b ys ih =>
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        have byte := read 0 (by simp)
        simp only [Nat.add_zero,List.cons_append,List.getElem_cons_zero] at byte
        have user : AddressSpace.isUserAddress (a+off) = true := decide_eq_true (by simp at low; omega)
        have nz : b ≠ 0 := fun eq => clean (eq ▸ List.mem_cons_self)
        have tail := ih (off+1) fuel (b::acc) (by simpa using size) (by simp at low ⊢; omega)
          (fun h => clean (List.mem_cons_of_mem _ h)) (by
            intro i hi
            simpa only [List.cons_append,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using read (i+1) (by simpa using hi))
        change (if !AddressSpace.isUserAddress (a+off) then _ else match sp.readByte? k.backing .read (a+off) with
          | none => _ | some v => if v = 0 then Files.CopyStringResult.copied acc.reverse else copyLoop sp k.backing a fuel (off+1) (v::acc)) = _
        simpa [user,byte,nz,List.reverse_cons,List.append_assoc] using tail
  change copyLoop sp k.backing a n 0 [] = _
  simpa only [Nat.add_zero,List.reverse_nil,List.nil_append] using
    go xs 0 n [] room (by simpa using str.buffer.bound) str.nonzero (by simpa using str.buffer.byte)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
