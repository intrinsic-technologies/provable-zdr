import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Output
import ProvableZdr.Gate.Proof.Files.PrivateCopy
import ProvableZdr.Gate.Contracts.Sink.Readback
import ProvableZdr.Gate.Contracts.Wire.ReadbackPages
import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Contracts

/-- Read back precisely the reported prefix of a scalar copy into PID 1. An invocation
may have copied more bytes than the pipe reports. -/
theorem parentReadback {k sc : KernelData} {after : KernelState} {t finalTask : Task}
    {a n : Nat} {bytes : List UInt8}
    (current : k.currentTask? = some t) (parent : t.space = ⟨0⟩)
    (priv : Control.PrivateWrites k) (pages : ∀ sp, k.space? ⟨0⟩ = some sp →
      Control.BackingPages sp k.backing.nextPage)
    (copy : k.copyToUser a bytes = some sc)
    (found : after.external.task? pid1 = some finalTask) (finalSpace : finalTask.space = t.space)
    (spaces : after.external.spaces = sc.spaces) (back : after.external.backing = sc.backing)
    (length : n ≤ bytes.length) (range : a + n ≤ AddressSpace.userAddressLimit) :
    memory after pid1 a n = some (octets (bytes.take n)) := by
  obtain ⟨_,who,sp,atWho,atSp,stored⟩ := Attempt.copyToUser_frame copy
  cases Option.some.inj (current.symm.trans atWho)
  have eq := (Proof.Files.private_copy_files priv current parent copy).1
  have sp0 : k.space? ⟨0⟩ = some sp := by
    rw [eq,parent] at atSp; exact atSp
  have stable := (privconst% ProvableZdr.Gate.Proof.Files.PrivateCopy ProvableZdr.Gate.Proof.Files.copy_pages_self)
    (Proof.Files.PrivatePages.of_files priv) sp0 a bytes.length
  rw [parent,stable] at stored
  obtain ⟨t',pos,readable⟩ := Wire.copyToUser_readable copy
  cases Option.some.inj (current.symm.trans pos)
  have phys (i) (lt : i < bytes.length) :
      ∃ m p, sp.mappingAt? (a+i) = some m ∧ m.backing = some p ∧ m.permissions.allows .read = true := by
    obtain ⟨sp',vm,page⟩ := readable i lt
    have rows : sc.space? t.space = some sp := atSp
    cases Option.some.inj (rows.symm.trans vm)
    unfold Wire.ReadablePage at page
    obtain ⟨m,hm,access⟩ := (Option.any_eq_true _ _).mp page
    obtain ⟨perm,live⟩ := Bool.and_eq_true_iff.mp access
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp live
    exact ⟨m,p,hm,hp,perm⟩
  have finalVm : after.external.space? finalTask.space = some sp := by
    simpa only [KernelData.space?,finalSpace,spaces] using atSp
  refine Sink.memory_after_copy found finalVm (back ▸ stored) ?_ ?_ length range ?_
  · intro i lt
    obtain ⟨m,p,hm,hp,_⟩ := phys i lt
    have loc : LinuxUserProofs.Memory.location sp (a+i) = some (p,(a+i)%BackingStore.pageSize) := by
      simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,hm,hp]
    exact ⟨_,_,loc,(pages sp sp0).allocated _ _ (VM.location_backing_page loc)⟩
  · intro i _ j _ diff cell left right
    have same := (pages sp sp0).separate _ _ cell left right
    omega
  · intro i lt
    obtain ⟨m,p,hm,hp,perm⟩ := phys i (by omega)
    simp [AddressSpace.readByte?,AddressSpace.resolve,hm,hp,perm]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
