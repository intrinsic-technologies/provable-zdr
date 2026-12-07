import ProvableZdr.Gate.Proof.Machine.Quiet.RestCopyLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.TranslatedStores
import ProvableZdr.Gate.Proof.Sub.GenModel.StoreFacts

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers

/-- The checks on a PID-1 store apply even if the generated instruction subsequently traps.
The writable destination cannot alias a read-only mapping of the same address space. -/
private theorem store_byte {k : KernelData} (valid : ParentBssValid k) (on : k.current = some pid1)
    (addr : Nat) (byte : UInt8) {m : AddressSpace.Mapping}
    (hit : (LinuxUserProofs.Memory.space k).mappingAt? addr = some m)
    (allowed : m.pagePermissions.write = true) :
    ImageStorage k (Machine.Platform.writeByte k addr byte) := by
  have vm := Memory.space_present k addr m hit
  obtain ⟨task,selected,space⟩ := Option.bind_eq_some_iff.mp vm
  have row : k.task? pid1 = some task := by simpa [KernelData.currentTask?,on] using selected
  have sid := valid.pid1Space task row
  rw [sid] at space
  obtain ⟨dest,back⟩ := Memory.backed_of_page_permissions (access := .write) allowed
  have loc : (LinuxUserProofs.Memory.space k).resolve addr =
      some (m,dest,addr % BackingStore.pageSize) := by simp [AddressSpace.resolve,hit,back]
  simp only [Machine.Platform.writeByte,vm,AddressSpace.writeByte,loc]
  refine ⟨Nat.le_refl _,fun _ _ before => before,?_,id⟩
  intro a old pb mapped ro backed _ off bound
  have mapped' : (LinuxUserProofs.Memory.space k).mappingAt? a = some old := by
    simpa only [KernelData.mappingAt?,space,Option.bind_some] using mapped
  have distinct : dest ≠ pb := by
    rintro rfl
    have atDest : VM.backingPage (LinuxUserProofs.Memory.space k) addr = some dest := by
      simp [VM.backingPage,hit,back]
    have atOld : VM.backingPage (LinuxUserProofs.Memory.space k) a = some dest := by
      simp [VM.backingPage,mapped',backed]
    have page := valid.unique _ space _ _ dest (VM.location_backing_page (by
      rw [VM.location_eq_backingPage,atDest]; rfl)) (VM.location_backing_page (by
      rw [VM.location_eq_backingPage,atOld]; rfl))
    change (LinuxUserProofs.Memory.space k).mapping? (addr / BackingStore.pageSize) = some m at hit
    rw [page] at hit
    cases Option.some.inj (hit.symm.trans mapped')
    cases b : m.backing <;> cases kind : m.kind <;> cases mode : m.fileState <;>
      simp_all [AddressSpace.Mapping.pagePermissions]
  exact (Memory.read_write _ _ _ _ _ byte (Nat.mod_lt _ (by decide)) bound).trans
    (ite_eq_right (fun same => distinct (congrArg Prod.fst same)))

private def StoreFrame (k u : KernelData) : Prop :=
  k.current = some pid1 → ParentBssValid k →
    u.current = some pid1 ∧ ParentBssValid u ∧ ImageStorage k u

private theorem StoreFrame.trans {k u v} (a : StoreFrame k u) (b : StoreFrame u v) : StoreFrame k v := by
  intro on valid
  obtain ⟨next, bounds, image⟩ := a on valid
  obtain ⟨last, after, frame⟩ := b next bounds
  exact ⟨last,after,image.trans frame⟩

private theorem mem_store (k : KernelData) (addr : BitVec 64) {n : Nat} (v : BitVec n)
    (bound : addr.toNat + n / 8 ≤ 2^64) (access : Accessible .Memory_Write k addr (n / 8)) :
    StoreFrame k (X86Proofs.memStore k addr v) := by
  let I := fun u : KernelData => LinuxUserProofs.Memory.space u = LinuxUserProofs.Memory.space k ∧ StoreFrame k u
  suffices I (X86Proofs.memStore k addr v) from this.2
  apply List.foldlRecOn (motive := I) _ _ ⟨rfl,fun on valid => ⟨on,valid,.same rfl rfl⟩⟩
  intro u prior i mem
  have lt := List.mem_range.mp mem
  obtain ⟨m,found,allowed⟩ := access i lt
  have offset : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  let x := (addr + BitVec.ofNat 64 i).toNat
  let byte := UInt8.ofNat (v.toNat >>> (8*i))
  have mapped : (LinuxUserProofs.Memory.space u).mappingAt? x = some m := by
    simpa only [prior.1,x,offset] using found
  refine ⟨(Memory.writeByte_space u x byte).trans prior.1,prior.2.trans ?_⟩
  intro on valid
  have frame := store_byte valid on x byte mapped allowed
  change (Machine.Platform.writeByte u x byte).current = some pid1 ∧
    ParentBssValid (Machine.Platform.writeByte u x byte) ∧ ImageStorage u (Machine.Platform.writeByte u x byte)
  rw [Memory.writeByte_eq]
  exact ⟨on,valid.of_sameSpace0 rfl valid.pid1Space (Memory.writeByte_eq u x byte ▸ frame.cursor),
    Memory.writeByte_eq u x byte ▸ frame⟩

/-- The CPU can alter the parent's ELF bytes only through a successful write translation.
Every such store preserves the loaded read-only pages. -/
private theorem generated_store : LinuxUserProofs.Generated.Store.TranslatedStore StoreFrame := by
  intro tsc s mid u l p mode pf writing translated n aligned count value r ran
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
  obtain ⟨eq,bound,access,identity⟩ := Quiet.translate_write_access writing translated
  subst mid
  rw [count] at bound access identity
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  have effect := X86Proofs.physicalMemWrite_run n aligned identity value s (LinuxUserProofs.smrrUnblocked tsc s)
    (fun _ _ => by rw [Memory.physicalRead_eq]; split <;> rfl)
  change (Physical_Mem_Write (σ := KernelData) p n value).run s = (r,u) at ran
  rw [effect] at ran
  cases ran
  exact mem_store s.external _ value (by omega) access

theorem generated_parent_image {s u : KernelState} {tsc : BitVec 64} {pf : Bool}
    (step : LinuxUserProofs.StepAt tsc pf s u) (on : s.external.current = some pid1)
    (valid : ParentBssValid s.external) :
    u.external.current = some pid1 ∧ ParentBssValid u.external ∧ ImageStorage s.external u.external := by
  apply Sub.GenModel.generatedStepRelation (R := StoreFrame)
    (fun k current bounds => ⟨current,bounds,.same rfl rfl⟩) (fun {_ _ _} => StoreFrame.trans) _ generated_store s u tsc pf step on valid
  intro k tid task trap current found _ selected bounds
  cases Option.some.inj (current.symm.trans selected)
  refine ⟨selected,bounds.of_sameSpace0 rfl ?_ (Nat.le_refl _),.same rfl rfl⟩
  intro t row
  simp only [task?_setTask,ite_true] at row
  cases Option.some.inj row
  exact bounds.pid1Space task found

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
