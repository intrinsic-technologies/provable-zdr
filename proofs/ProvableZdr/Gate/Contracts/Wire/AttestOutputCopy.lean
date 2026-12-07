import ProvableZdr.Gate.Contracts.Wire.AttestCopies
import ProvableZdr.Gate.Proof.Crypto.Deployment.Segments
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.UserCopy
import LinuxUserProofs.VM.Iovec

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Copying into resident gate BSS uses exactly the backing returned by the
address space's checked write. -/
theorem bss_copy_with_write {h s w} (inv : Invariant installed h s w)
    {k : KernelData} {t : Task} {sp : AddressSpace}
    (current : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (original : s.external.space? ⟨0⟩ = some sp) (cursor : k.backing.nextPage = s.external.backing.nextPage)
    (addr : BitVec 64) (bytes : List UInt8) (low : 0x408000 ≤ addr.toNat)
    (high : addr.toNat + bytes.length ≤ 0x554728) :
    ∃ b : BackingStore, b.nextPage = k.backing.nextPage ∧
      k.copyToUser addr.toNat bytes = some {k with backing := b} ∧
      sp.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length ∧
      sp.writeBytes k.backing addr.toNat bytes = some b := by
  have machine := inv.endpoint.refined.machine
  have data := Crypto.gateData_of_layout machine.images machine.privateWrites original
  have space : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,current,vm]
  have placed : LinuxUserProofs.Memory.space k = sp := by simp [LinuxUserProofs.Memory.space,space]
  have full : sp.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length := by
    have cover := VM.accessiblePrefix_of_accessible k addr bytes.length .Memory_Write (.inr rfl)
    rw [← placed]
    apply cover
    · intro j hj
      obtain ⟨m,_,look,_,_,_,perms⟩ := data (addr.toNat+j) (by
        change 0x408000 ≤ _ ∧ _ < 0x408000+0x14c728; omega)
      exact ⟨m,placed ▸ look,by rw [perms]; rfl⟩
    · change _ ≤ 2^47; omega
    · intro a p off mapped
      rw [placed] at mapped
      rw [cursor]
      exact (machine.backingPages _ original).allocated _ _ (VM.location_backing_page mapped)
  have privatePages : VM.NoFilePages sp addr.toNat bytes.length := by
    intro page lower upper m atPage
    have start : 0x408000 ≤ page * 4096 ∧ page * 4096 < 0x554728 := by
      simp only [BackingStore.pageSize] at lower upper
      omega
    obtain ⟨other,p,look,back,_,kind,_⟩ := data (page * 4096) start
    change sp.mapping? ((page*4096)/4096) = some other at look
    simp only [Nat.mul_div_cancel _ (by decide : 0 < 4096)] at look
    cases Option.some.inj (look.symm.trans atPage)
    simp [AddressSpace.Mapping.showsFile,back,kind]
  let b := bytes.zipIdx.foldl (fun b pair => sp.writeByte b (addr.toNat+pair.2) pair.1) k.backing
  have write : sp.writeBytes k.backing addr.toNat bytes = some b := by
    simp [AddressSpace.writeBytes,full,privatePages.showsFileIn,guard,b]
  have copy : k.copyToUser addr.toNat bytes = some {k with backing := b} := by
    rw [VM.copyToUser_of_noFile current vm privatePages,write]; rfl
  exact ⟨b,VM.writeBytes_nextPage write,copy,full,write⟩

private theorem bss_copy_witness {h s w} (inv : Invariant installed h s w)
    {k : KernelData} {t : Task} {sp : AddressSpace}
    (current : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (original : s.external.space? ⟨0⟩ = some sp) (cursor : k.backing.nextPage = s.external.backing.nextPage)
    (addr : BitVec 64) (bytes : List UInt8) (low : 0x408000 ≤ addr.toNat)
    (high : addr.toNat + bytes.length ≤ 0x554728) :
    ∃ b : BackingStore, b.nextPage = k.backing.nextPage ∧
      k.copyToUser addr.toNat bytes = some {k with backing := b} ∧
      sp.accessiblePrefix k.backing .write addr.toNat bytes.length = bytes.length := by
  obtain ⟨b,pages,copy,full,_⟩ := bss_copy_with_write inv current vm original cursor addr bytes low high
  exact ⟨b,pages,copy,full⟩

end ProvableZdr.Gate.Contracts.Wire
