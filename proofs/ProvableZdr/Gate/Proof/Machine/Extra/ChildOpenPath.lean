import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenLookup

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem readPrefix_cons {sp : AddressSpace} {back : BackingStore} {a n b bs}
    (read : (sp.readPrefix back .read a (n+1)).bytes = b :: bs) :
    AddressSpace.isUserAddress a = true ∧ sp.readByte? back .read a = some b ∧
      (sp.readPrefix back .read (a+1) n).bytes = bs := by
  cases inside : AddressSpace.isUserAddress a <;>
    simp only [AddressSpace.readPrefix,inside,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at read
  · cases read
  · cases byte : sp.readByte? back .read a with
    | none => rw [byte] at read; cases read
    | some hd =>
      rw [byte] at read
      obtain ⟨rfl, tail⟩ := List.cons.inj read
      exact ⟨rfl,rfl,tail⟩

theorem copy_open_path {sp : AddressSpace} {back : BackingStore} {a} {name : UInt8}
    (nameByte : name ≠ 0) (read : (sp.readPrefix back .read a 3).bytes = [47,name,0]) :
    copyPath sp back a = .copied [47,name] := by
  obtain ⟨here, slash, tail⟩ := readPrefix_cons read
  obtain ⟨there, letter, tail⟩ := readPrefix_cons tail
  obtain ⟨last, nul, _⟩ := readPrefix_cons tail
  have walk {f : Nat → Nat → List UInt8 → CopyStringResult}
      (next : ∀ n i acc, f (n+1) i acc =
        (if !AddressSpace.isUserAddress (a+i) then .error .badAddress else
         match sp.readByte? back .read (a+i) with
         | none => .error .badAddress
         | some b => if b = 0 then .copied acc.reverse else f n (i+1) (b::acc))) :
      f pathMax 0 [] = .copied [47,name] := by
    change f (4095+1) 0 [] = _
    rw [next]
    simp only [Nat.add_zero,here,Bool.not_true,Bool.false_eq_true,↓reduceIte,slash,
      show (47 : UInt8) ≠ 0 by decide]
    rw [next]
    simp only [there,Bool.not_true,Bool.false_eq_true,↓reduceIte,letter,nameByte]
    rw [next]
    simp only [Nat.add_assoc] at last nul
    simp only [last,Bool.not_true,Bool.false_eq_true,↓reduceIte,nul]
    rfl
  have copied : copyString sp back a pathMax = .copied [47,name] := by
    unfold copyString; apply walk; intros; rfl
  simp only [copyPath,copied]

/-- Decode the actual pathname copied by the handler from its current
address space and the three bytes required by the engine call policy. -/
theorem prepared_path {s : KernelState} {rs : Open.Resources} {addr mode path}
    (policy : Llama2c.OpenPathOk s addr) (space : s.external.currentSpace? = some rs.space)
    (copied : Open.prepare s.external rs (readRequest addr mode) = .ready path) :
    path = [47,109] ∨ path = [47,116] := by
  obtain ⟨sp, vm, literal⟩ := policy
  cases Option.some.inj (vm.symm.trans space)
  have readName {name : UInt8} (nameByte : name ≠ 0)
      (bytes : (rs.space.readPrefix s.external.backing .read addr.toNat 3).bytes = [47,name,0]) :
      path = [47,name] := by
    have got := copy_open_path nameByte bytes
    unfold Open.prepare at copied
    split at copied <;> try contradiction
    split at copied <;> try contradiction
    change (match copyPath rs.space s.external.backing addr.toNat with
      | .copied bs => Open.PreparationResult.ready bs
      | .error err => .pathFailure err.toErrno) = .ready path at copied
    rw [got] at copied
    exact (Open.PreparationResult.ready.inj copied).symm
  rcases literal with checkpoint | tokenizer
  · exact .inl (readName (by decide) (checkpoint.trans (by decide +kernel)))
  · exact .inr (readName (by decide) (tokenizer.trans (by decide +kernel)))

end ProvableZdr.Gate.Proof.Extra.ChildTrack
