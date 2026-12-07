import ProvableZdr.Gate.Proof.Machine.Quiet.GeneratedStores

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers
open LinuxUserProofs.SpecMRun LinuxUserProofs.Platform

private theorem fault_ne_ok {α} (s u : KernelState) (v : α) (l mode present) :
    (Machine.Platform.pageFault l mode present).run s ≠ (.ok v,u) := by
  unfold Machine.Platform.pageFault
  rw [run_bind]
  rcases hc : (Calculate_Page_Fault_Error_Code l mode present).run s with ⟨r,mid⟩
  cases r <;> intro bad <;> cases bad

/-- Inverting a successful translation fragment recovers its mapping, permissions and byte range. -/
theorem fragment_access {s u : KernelState} {l : Address_Translation} {mode pf tr}
    (run : (Machine.Platform.fragment l mode pf).run s = (.ok tr,u))
    (fits : l.num_bytes.toNat ≤ pageRest l.linear_address) :
    u = s ∧ tr.physical_address = l.linear_address ∧ tr.size_in_bytes = l.num_bytes ∧
      tr.memory_type = .Memory_Type_Write_Back ∧ l.linear_address.toNat + l.num_bytes.toNat ≤ 2 ^ 47 ∧
      Accessible mode s.external l.linear_address l.num_bytes.toNat := by
  unfold Machine.Platform.fragment at run
  simp only [run_bind, Fetch.run_get] at run
  split at run
  · cases run
  · rename_i bound
    cases hsp : s.external.currentSpace? with
    | none => rw [hsp] at run; cases run
    | some sp =>
      simp only [hsp] at run
      cases hm : sp.mappingAt? l.linear_address.toNat with
      | none => simp only [hm] at run; exact False.elim (fault_ne_ok _ _ _ _ _ _ run)
      | some m =>
        simp only [hm] at run
        split at run
        · exact False.elim (fault_ne_ok _ _ _ _ _ _ run)
        · rename_i allowed
          cases run
          refine ⟨rfl,rfl,rfl,rfl,Nat.le_of_not_lt bound,?_⟩
          intro i hi
          refine ⟨m,?_,by simpa using allowed⟩
          have divEq : (l.linear_address.toNat + i) / BackingStore.pageSize =
              l.linear_address.toNat / BackingStore.pageSize := by
            unfold pageRest BackingStore.pageSize at fits
            unfold BackingStore.pageSize
            omega
          simpa only [LinuxUserProofs.Memory.space,hsp,Option.getD_some,AddressSpace.mappingAt?,divEq] using hm

/-- A successful hardware write translation preflights each byte below the user limit.
The result is the actual identity translation, whether one or two pages were involved. -/
theorem translate_write_access {s u : KernelState} {l p : Address_Translation} {mode pf}
    (writing : Machine.Platform.access mode = .write)
    (run : (Machine.Platform.translate l mode pf).run s = (.ok p,u)) :
    u = s ∧ l.linear_address.toNat + l.num_bytes.toNat ≤ 2 ^ 47 ∧
      Accessible .Memory_Write s.external l.linear_address l.num_bytes.toNat ∧
      X86Proofs.IdentityAccess p l.linear_address l.num_bytes.toNat := by
  have noRead : (mode == .Memory_Read) = false := by cases mode <;> first | rfl | contradiction
  have wmode : Machine.Platform.access .Memory_Write = .write := rfl
  unfold Machine.Platform.translate at run
  simp only [run_bind,Fetch.run_get,noRead,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false] at run
  split at run
  · cases run
  · split at run
    · cases run
    · rename_i allowed
      have cpl : l.translation_cpl = 3 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at allowed
        exact allowed.1.1
      split at run
      · cases run
      · rename_i length
        have small : l.num_bytes.toNat ≤ pageRest l.linear_address + BackingStore.pageSize := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at length
          exact Nat.le_of_not_lt length.2
        split at run
        · rename_i fits
          rw [run_bind] at run
          rcases hf : (Machine.Platform.fragment l mode pf).run s with ⟨res,mid⟩
          rw [hf] at run
          cases res with
          | error e => cases run
          | ok tr =>
            obtain ⟨rfl,addr,size,wb,bound,rights⟩ := fragment_access hf fits
            cases run
            refine ⟨rfl,bound,?_,?_,?_,?_,?_⟩
            · simpa only [Accessible,writing,wmode] using rights
            · rw [show ({l with is_split_access := false, translation1 := tr} : Address_Translation).translation_cpl = 3 from cpl]; decide
            · intro bad; contradiction
            · intro i; simp [X86.Machine.Bindings.PhysicalAccess.physicalByteAddress,addr]
            · exact wb
        · rename_i crossing
          let n := pageRest l.linear_address
          let left := {l with num_bytes := (n : Int)}
          let right := {l with linear_address := BitVec.ofNat 64 (l.linear_address.toNat + n), num_bytes := l.num_bytes - (n : Int)}
          change (do let a ← Machine.Platform.fragment left mode pf
                     let b ← Machine.Platform.fragment right mode pf
                     pure {l with is_split_access := true, translation1 := a, translation2 := b}).run s = _ at run
          rw [run_bind] at run
          rcases h1 : (Machine.Platform.fragment left mode pf).run s with ⟨r1,s1⟩
          rw [h1] at run
          cases r1 with
          | error => cases run
          | ok a =>
            have f1 := fragment_access h1 (by simp [left,n])
            obtain ⟨eq1,aaddr,alen,wb,bound1,rights1⟩ := f1
            subst s1
            have npos : 0 < n := pageRest_pos _
            have crossed : n < l.num_bytes.toNat := Nat.lt_of_not_ge crossing
            change l.linear_address.toNat + (n : Int).toNat ≤ 2 ^ 47 at bound1
            rw [Int.toNat_natCast] at bound1
            have second : right.linear_address.toNat = l.linear_address.toNat + n := by
              change (BitVec.ofNat 64 (l.linear_address.toNat + n)).toNat = _
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have boundary : (l.linear_address.toNat + n) % 4096 = 0 := by
              dsimp only [n,pageRest,BackingStore.pageSize]; omega
            have f2fits : right.num_bytes.toNat ≤ pageRest right.linear_address := by
              unfold pageRest
              rw [second]
              change (l.num_bytes - (n : Int)).toNat ≤ 4096 - (l.linear_address.toNat + n) % 4096
              rw [boundary]
              change l.num_bytes.toNat ≤ n + 4096 at small
              omega
            dsimp only at run
            rw [run_bind] at run
            rcases h2 : (Machine.Platform.fragment right mode pf).run s with ⟨r2,s2⟩
            rw [h2] at run
            cases r2 with
            | error => cases run
            | ok b =>
              obtain ⟨eq2,baddr,_,_,bound2,rights2⟩ := fragment_access h2 f2fits
              subst s2
              cases run
              have rcount : right.num_bytes.toNat = l.num_bytes.toNat - n := by
                change (l.num_bytes - (n : Int)).toNat = _; omega
              rw [second,rcount] at bound2
              refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, wb⟩
              · intro i hi
                by_cases low : i < n
                · have rr := rights1 i (by simpa only [left,Int.toNat_natCast] using low)
                  simpa only [left,writing,wmode] using rr
                · obtain ⟨m,hm,perm⟩ := rights2 (i-n) (by rw [rcount]; omega)
                  rw [second,show l.linear_address.toNat + n + (i-n) = l.linear_address.toNat + i by omega] at hm
                  exact ⟨m,hm,by simpa only [writing,wmode] using perm⟩
              · change 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; rw [cpl]; decide
              · intro _; rw [alen]; change 0 < (n : Int) ∧ (n : Int) < (l.num_bytes.toNat : Int); omega
              · intro i
                unfold X86.Machine.Bindings.PhysicalAccess.physicalByteAddress
                simp only [Bool.true_and,decide_eq_true_eq,alen,left,aaddr,baddr,right,Int.toNat_natCast,BitVec.add_eq]
                split
                · apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
                · rfl

/-- A physical store using the record returned by the Linux write translator preserves
all file pages, for any outcome of the store: the translated store succeeds. Both the split
and single-page translations are covered. -/
theorem translatedPhysicalStoreAny (tsc : BitVec 64) {s mid u : KernelState} {l p : Address_Translation} {mode pf}
    (writing : Machine.Platform.access mode = .write)
    (translated : (Machine.Platform.translate l mode pf).run s = (.ok p,mid))
    {n : Nat} (aligned : n % 8 = 0) (count : l.num_bytes.toNat = n / 8) (value : BitVec n) {r}
    (ran : letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
           (Physical_Mem_Write (σ := KernelData) p n value).run mid = (r,u))
    (sealedPages : FilePagesSealed s.external) :
    Files.InodeFrame s.external u.external ∧ FilePagesSealed u.external := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
  obtain ⟨eq,bound,accessible,identity⟩ := translate_write_access writing translated
  subst mid
  rw [count] at bound accessible identity
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have smrr := LinuxUserProofs.smrrUnblocked tsc s
  have effect := X86Proofs.physicalMemWrite_run n aligned identity value s smrr
    (fun _ _ => by rw [Memory.physicalRead_eq]; split <;> rfl)
  change (Physical_Mem_Write (σ := KernelData) p n value).run s = (r,u) at ran
  rw [effect] at ran
  cases ran
  exact generatedMemStore sealedPages _ value (by omega) accessible

end ProvableZdr.Gate.Proof.Quiet
