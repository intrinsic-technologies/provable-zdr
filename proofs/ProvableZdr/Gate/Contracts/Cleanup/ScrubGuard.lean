import ProvableZdr.Gate.Contracts.Cleanup.ScrubFetch
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Loader Control X86Proofs
open X86 X86.UserProcess X86Proofs.Lift

/-- Every byte of the gate BSS can be stored without touching a cell of the
lifted code. The separation is at the boot image's physical page identities. -/
theorem writable_gate_bss {h s} (layout : ImageLayout h s) (priv : PrivateWrites s.external)
    (active : Control.selected s) {a : BitVec 64} (lo : 0x408000 ≤ a.toNat)
    (hi : a.toNat < 0x408000 + 0x14c728) : Writable Img.code s.external a 1 := by
  let bss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  let text : LoadSegment := ⟨5,0x23000,0x400000,0x698f,0x698f,4096⟩
  have bssIn : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have textIn : text ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨arg,cfg,choice,sp,_,vm,_,segs⟩ := layout.source
  have offset : a.toNat - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  have addr : bss.vaddr + (a.toNat - 0x408000) = a.toNat := by change 0x408000 + _ = _; omega
  obtain ⟨cur,m,p,found,atDst,back,perm,_,_⟩ := layout.segment bssIn offset
  cases Option.some.inj (found.symm.trans vm)
  rw [addr] at atDst
  have writable : m.permissions.write = true := by rw [perm]; decide
  have anon := priv.anonymous _ vm _ _ atDst writable
  have page : m.pagePermissions.write = true := by simp [AddressSpace.Mapping.pagePermissions,back,anon,writable]
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    obtain ⟨t,tidget⟩ : ∃ t, s.external.task? pid1 = some t := by
      cases e : s.external.task? pid1 with
      | none =>
        have live := active.2
        rw [e] at live
        exact (Bool.noConfusion live)
      | some t => exact ⟨_,rfl⟩
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,
      active.1,tidget,layout.taskSpace _ tidget,vm]
  refine ⟨?_,?_,?_⟩
  · change a.toNat + 1 ≤ 2^47; omega
  · intro j bound
    obtain rfl : j = 0 := by omega
    exact ⟨m,by simpa [selected] using atDst,page⟩
  · intro x member i iBound j jBound cell atCode atStore
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [selected, show x.1 + BitVec.ofNat 64 0 = x.1 from BitVec.add_zero _] at atCode
    rw [selected, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at atStore
    obtain ⟨off,bound,ip,_⟩ := gate_text_byte member
    obtain ⟨other,v,q,vs,atIp,vback,vperm,_,_⟩ := layout.segment textIn (show off < text.memsz from bound)
    cases Option.some.inj (vs.symm.trans vm)
    have textAddr : text.vaddr + off = x.1.toNat := ip.symm
    rw [textAddr] at atIp
    have left := (segs bss bssIn _ offset).1
    have right := (segs text textIn _ bound).1
    rw [addr] at left
    rw [textAddr] at right
    have ro : v.permissions.write = false := by rw [vperm]; decide
    have apart := loaded_pages_separate (left.symm.trans atDst) (right.symm.trans atIp) back vback writable ro
    rw [Memory.location_of_mapping _ _ _ _ atIp vback] at atCode
    rw [Memory.location_of_mapping _ _ _ _ atDst back] at atStore
    exact apart (congrArg Prod.fst (Option.some.inj (atStore.trans atCode.symm)))

end ProvableZdr.Gate.Proof.Cleanup
