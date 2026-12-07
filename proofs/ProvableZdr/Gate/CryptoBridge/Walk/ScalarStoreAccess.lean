import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStore

namespace ProvableZdr.Gate.CryptoBridge.ScalarStore
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Every low byte in a resident entry footprint belongs to the invocation's watched set. -/
theorem watchFootprint {b s initial im inside f g n m} {v : Crypto.EntryView s initial}
    (fp : Crypto.Footprint v im)
    (src : Crypto.KeyCursor b v.watch f g n m initial (Crypto.runnerRAM v) s)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space s.external) inside)
    (a : BitVec 64) (low : a.toNat < 2^32) (hit : inside a.toNat) : v.watch a := by
  obtain ⟨mapping, page, found, backed, kind, perm⟩ := resident _ hit
  have vm : LinuxUserProofs.Memory.space s.external = v.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, src.solo.current, v.pid, v.vm]
  rw [vm] at found
  have read : mapping.permissions.allows .read = true := by
    have bit : mapping.permissions.read = true := by
      simpa [AddressSpace.Mapping.pagePermissions, kind, backed] using congrArg AddressSpace.Permissions.read perm
    simp [AddressSpace.Permissions.allows, bit]
  exact fp.low _ low (by simp [AddressSpace.readByte?, AddressSpace.resolve, found, backed, read])

theorem rawPre {x : ScalarStore} {r : RamState} :
    x.rawGuard r ↔ r.RIP = x.pc ∧ DataWritable r (x.addr r) (x.bits/8) := by
  unfold rawGuard
  split <;> constructor
  · intro h; exact ⟨h.rip, h.write⟩
  · rintro ⟨ip, data⟩; exact ⟨ip, data, data.mem⟩
  · intro h; exact ⟨h.rip, h.write⟩
  · rintro ⟨ip, data⟩; exact ⟨ip, data⟩

private theorem kernelPre {x : ScalarStore} {k : KernelState} (i : StepInputs) (ip : k.RIP = x.pc)
    (low : (x.addr (attemptState k i.bits)).toNat + x.bits/8 ≤ 2^47)
    (access : Accessible .Memory_Write k.external (x.addr (attemptState k i.bits)) (x.bits/8)) :
    x.processGuard (attemptState k i.bits) := by
  unfold processGuard
  split <;> intro t pf <;>
    (letI := Platform.Profile.bindings t
     letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
     letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
     letI := memoryModel t pf
     letI := dataModel t pf
     first | exact ⟨ip, ⟨low, access, trivial⟩, access⟩ | exact ⟨ip, low, access, trivial⟩)

/-- The selected store guard and the footprint of its evaluated writes supply the
restricted guard, the kernel's first-try guard and the RMW input on both machines. -/
theorem access {text} {table : BodyTable text} {row : LinkedRule text} {x : ScalarStore} (checked : x.Checked row)
    {inside b origin initial im j r p k} {v : Crypto.EntryView origin initial} (fp : Crypto.Footprint v im)
    (here : Crypto.KeyReach table inside b v.watch initial (Crypto.runnerRAM v) origin j r p k)
    (bigCPU : Ascon.AtCPU v.watch r k) (smallCPU : Ascon.AtCPU v.watch p k)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside)
    (watched : rmw x.op = true → ∀ a : BitVec 64, a.toNat < 2^32 → inside a.toNat → v.watch a)
    (guard : row.ramGuard r) (bounded : ∀ w ∈ (row.ramEffect r).writes, ∀ addr, w.component.Covers addr → inside addr.toNat)
    (i : StepInputs) :
    row.ramGuard p ∧ row.guard (attemptState k i.bits) ∧
    (rmw x.op = true → memLoad r.external (x.addr r) x.bits = memLoad (attemptState k i.bits).external (x.addr (attemptState k i.bits)) x.bits) ∧
    (rmw x.op = true → memLoad p.external (x.addr p) x.bits = memLoad (attemptState k i.bits).external (x.addr (attemptState k i.bits)) x.bits) := by
  rw [checked.bareGuard] at guard ⊢
  obtain ⟨ip, data⟩ := rawPre.mp guard
  have low : (x.addr r).toNat + x.bits/8 ≤ 2^32 := data.low
  have pos : k.RIP = x.pc := bigCPU.rip.symm.trans ip
  have peer : x.addr p = x.addr r := x.addr_eq (smallCPU.regs.trans bigCPU.regs.symm)
  have dest : x.addr (attemptState k i.bits) = x.addr r := x.addr_eq bigCPU.regs.symm
  have restricted := ((here.rawPermissions fp (x.addr r) (x.bits/8)).2).mp data
  obtain ⟨wr, member, word⟩ := x.destination r
  rw [checked.bareEffect] at bounded
  have lowUser : (x.addr r).toNat + x.bits/8 ≤ 2^47 := by omega
  have perm := (resident.operand bounded member word lowUser).1
  have inWatch (isRmw : rmw x.op = true) (j : Nat) (hj : j < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 j) := by
    have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    apply watched isRmw
    · rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small]; omega
    · exact bounded _ member _ (word ▸ (show (Component.mem (x.addr r) (x.bits/8)).Covers _ from ⟨j, hj, rfl⟩))
  refine ⟨rawPre.mpr ⟨smallCPU.rip.trans pos, peer ▸ restricted⟩, ?_, ?_, ?_⟩
  · rw [checked.kernelGuard]
    exact kernelPre i pos (dest ▸ lowUser) (dest ▸ perm)
  · intro isRmw; rw [dest]; exact bigCPU.bytes.load _ _ (inWatch isRmw)
  · intro isRmw; rw [peer, dest]; exact smallCPU.bytes.load _ _ (inWatch isRmw)

end ProvableZdr.Gate.CryptoBridge.ScalarStore
