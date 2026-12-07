import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOrdinary
import ProvableZdr.Gate.Proof.Machine.Pid1Install

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls

theorem install {k : KernelData} {owner table fd} (f : OpenFile) (flag : Bool) (prior : Holds k)
    (atTable : k.fileTable? owner = some table) (vacant : table.occupied fd = false)
    (socketOwner : ∀ sid, f.target = .socket sid → ∃ t, k.task? pid1 = some t ∧ t.fileTable = owner) :
    Holds (k.installOpenFile owner fd f flag) := by
  intro id file sid hit target
  rw [openFiles_installOpenFile] at hit
  split at hit
  · rename_i eq
    subst id
    cases hit
    obtain ⟨t,row,rfl⟩ := socketOwner sid target
    have row' : (k.installOpenFile t.fileTable fd f flag).task? pid1 = some t := row
    have installed := fileTable?_installed k atTable fd f flag
    exact ⟨fd,by simp only [slot,row',installed,descriptors_insert,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]⟩
  · obtain ⟨n,held⟩ := prior _ _ _ hit target
    simp only [slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at held ⊢
    obtain ⟨t,row,tab,tabled,e,atFd,rfl⟩ := held
    have disjoint : t.fileTable ≠ owner ∨ n ≠ fd := by
      by_cases eq : t.fileTable = owner
      · right
        rintro rfl
        cases Option.some.inj ((eq ▸ tabled).symm.trans atTable)
        simp only [FileTable.occupied,atFd,Option.isSome_some,Bool.true_or] at vacant
        contradiction
      · exact Or.inl eq
    obtain ⟨tab',atTab,now,_⟩ := AllocationRows.install_entry f flag disjoint
      (show TableEntry k t.fileTable n e from ⟨tab,tabled,atFd,Option.isSome_iff_exists.mpr ⟨file,hit⟩⟩)
    exact ⟨n,t,row,tab',atTab,e,now,rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
