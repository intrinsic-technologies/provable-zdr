import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ParentRead
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenRetry
import LinuxUserProofs.VM.ReadFile

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

private theorem prefixByte (sp : AddressSpace) (b : BackingStore) (acc : AddressSpace.Access)
    (n a i : Nat) (hit : i < (sp.readPrefix b acc a n).bytes.length) :
    ∃ v, sp.readByte? b acc (a+i) = some v := by
  induction n generalizing a i with
  | zero => cases hit
  | succ n ih =>
    unfold AddressSpace.readPrefix at hit
    split at hit
    · cases hit
    split at hit
    · cases hit
    · rename_i v read
      cases i with
      | zero => exact ⟨v,by simpa using read⟩
      | succ i =>
        obtain ⟨x,h⟩ := ih (a+1) i (by simpa using hit)
        exact ⟨x,by simpa [Nat.add_assoc,Nat.add_comm 1] using h⟩

/-- Every byte returned by a write-permission probe has allocated backing,
including on fresh stack pages installed during a retry. -/
theorem parentWritablePrefix {s : KernelState} {k : KernelData} {t : Task}
    (mi : MachineInv s) (growth : KernelFrame.Grows s.external k)
    (row : k.currentTask? = some t) (sid : t.space = ⟨0⟩) (a n) :
    VM.WritablePrefixAllocated k a n := by
  have alloc : PageAlloc k := growth.induct_state (A := PageAlloc) mi.peerPages.2
    (fun _ _ _ _ _ atStack old => old.step (PageStep.retryGrowth atStack old))
  intro sp found m bound copied
  have atSp : k.space? ⟨0⟩ = some sp := by
    simpa only [KernelData.currentSpace?,row,Option.bind_some,sid] using found
  by_cases zero : m = 0
  · simp [zero,AddressSpace.accessiblePrefix]
  have good (p : Nat) (lo : a ≤ p) (hi : p < a+m) :
      ∃ mp, sp.mappingAt? p = some mp ∧ mp.kernelAllows .write = true ∧
        mp.backing.any k.backing.allocated = true := by
    obtain ⟨v,read⟩ := prefixByte sp k.backing .write n a (p-a) (by omega)
    rw [Nat.add_sub_of_le lo] at read
    cases mapped : sp.mappingAt? p with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mapped] at read
    | some mp =>
      cases back : mp.backing with
      | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mapped,back] at read
      | some pb =>
        have loc : LinuxUserProofs.Memory.location sp p = some (pb,p % BackingStore.pageSize) := by
          simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,mapped,back]
        have below := alloc.parent sp atSp _ _ (VM.location_backing_page loc)
        have perm : mp.permissions.allows .write = true := by
          cases h : mp.permissions.allows .write
          · simp [AddressSpace.readByte?,AddressSpace.resolve,mapped,back,h] at read
          · rfl
        exact ⟨mp,rfl,by simp [AddressSpace.Mapping.kernelAllows,AddressSpace.Mapping.present,perm,back],
          by simp [back,BackingStore.allocated,below]⟩
  unfold AddressSpace.accessiblePrefix
  rw [ite_eq_right zero]
  rw [(privconst% LinuxUserProofs.VM.UserMemory LinuxUserProofs.VM.go_full) sp k.backing .write a m good
    (BackingStore.pagesSpanned a m) a (Nat.le_refl _) (by omega) (by
      simp only [BackingStore.pagesSpanned,BackingStore.pageSize]; omega)]
  omega

theorem ParentRegions.noFilePages {k : KernelData} (regions : ParentRegions k) {sp : AddressSpace}
    (atSp : k.space? ⟨0⟩ = some sp) (a n) : VM.NoFilePages sp a n := by
  intro page lo hi m mapped
  have nofile := ParentBssValid.mapping_noFile (fun key rg hit => by
    rcases (regions sp atSp key rg hit).1 with eq | eq <;> rw [eq] <;> rfl) mapped
  cases kind : m.kind <;> simp [kind,AddressSpace.BackingKind.filePage?] at nofile <;>
    cases back : m.backing <;> simp [AddressSpace.Mapping.showsFile,back,kind]

theorem ParentRegions.noSharedRead {k : KernelData} (regions : ParentRegions k)
    {ctx : Files.ReadTransferContext} (atSp : k.space? ⟨0⟩ = some ctx.space)
    (regular : Files.ReadRegularContext k ctx) : regular.destinationFollowsSource = false := by
  unfold Files.ReadRegularContext.destinationFollowsSource
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  rintro ⟨page,m⟩ member
  have mapped : ctx.space.mapping? page = some m := by
    rw [← LinuxUserProofs.Memory.getElem?_mappings]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have nofile := ParentBssValid.mapping_noFile (fun key rg hit => by
    rcases (regions _ atSp key rg hit).1 with eq | eq <;> rw [eq] <;> rfl) mapped
  cases kind : m.kind <;> simp_all [AddressSpace.BackingKind.filePage?]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
