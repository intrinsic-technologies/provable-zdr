import ProvableZdr.Gate.Proof.Machine.Quiet.RestHandlerLayout
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Contracts.Wire.ReadbackPages

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem private_page {k : KernelData} (valid : ParentBssValid k) {sp : AddressSpace}
    (row : k.space? ⟨0⟩ = some sp) (p : Nat) : k.copyFilePage ⟨0⟩ p = none := by
  have native : sp.copyFilePage k.backing p = none := by
    unfold AddressSpace.copyFilePage
    cases found : sp.mapping? p with
    | none => rfl
    | some m =>
      have plain := ParentBssValid.mapping_noFile (valid.noFileRegions sp row) found
      cases h : m.kind <;> simp_all [AddressSpace.BackingKind.filePage?] <;> cases m.backing <;> rfl
  simp [KernelData.copyFilePage,row,native]

private theorem private_pages {k : KernelData} (valid : ParentBssValid k) {sp : AddressSpace}
    (row : k.space? ⟨0⟩ = some sp) (addr len : Nat) : k.copyFilePages ⟨0⟩ addr len = k := by
  have go (n p : Nat) : KernelData.copyFilePages.go ⟨0⟩ k p n = k := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | split | simpa only [private_page valid row,Option.getD_none] using ih (p+1)
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact go _ _

/-- A kernel copy into PID 1 can touch only writable mappings. The parent's
page-table uniqueness excludes physical aliases of every read-only mapping. -/
theorem ImageStorage.copy {k u : KernelData} {addr bytes} (valid : ParentBssValid k)
    (current : k.current = some pid1) (copy : k.copyToUser addr bytes = some u) : ImageStorage k u := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨t,task,sp,vm,backing,written,rfl⟩ := copy
  have found : k.task? pid1 = some t := by simpa [KernelData.currentTask?,current] using task
  have home := valid.pid1Space t found
  obtain ⟨parent,_,_,row,_⟩ := valid.bssMapping 0x408000 (by decide)
  rw [home,private_pages valid row] at vm written ⊢
  have atSpace : k.space? ⟨0⟩ = some sp := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,current,found,home] using vm
  have full : sp.accessiblePrefix k.backing .write addr bytes.length = bytes.length := by
    unfold AddressSpace.writeBytes at written
    simp only [guard,Option.bind_eq_bind] at written
    split at written
    · rename_i ok
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    · contradiction
  refine ⟨Nat.le_of_eq (VM.writeBytes_nextPage written).symm,fun _ _ hit => hit,?_,id⟩
  intro a m pb hit ro back _ offset bound
  have before : sp.mappingAt? a = some m := by simpa only [KernelData.mappingAt?,atSpace,Option.bind_some] using hit
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.writeBytes_read_omit_range)
      _ bound written
  intro i hi seen
  obtain ⟨dst,mapped,allowed⟩ := Contracts.Wire.mapping_of_writable_prefix (Nat.le_add_right addr i)
    (show addr+i < addr+sp.accessiblePrefix k.backing .write addr bytes.length by rw [full]; omega)
  have writ : dst.permissions.write = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
  have loc {x} (h : VM.backingPage sp x = some pb) :
      LinuxUserProofs.Memory.location sp x = some (pb,x % BackingStore.pageSize) := by
    rw [VM.location_eq_backingPage,h]; rfl
  have page := valid.unique sp atSpace _ _ pb (VM.location_backing_page (loc seen))
    (VM.location_backing_page (loc (x := a) (by simp [VM.backingPage,before,back])))
  change sp.mapping? ((addr+i)/BackingStore.pageSize) = some dst at mapped
  rw [page] at mapped
  cases Option.some.inj (mapped.symm.trans before)
  exact Bool.noConfusion (writ.symm.trans ro)

end ProvableZdr.Gate.Proof.QuietRest
