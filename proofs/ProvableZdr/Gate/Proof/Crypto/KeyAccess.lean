import ProvableZdr.Gate.Proof.Crypto.KeyRowSteps
import ProvableZdr.Gate.CryptoBridge.AesGcm.OperandAccess

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- All three writable regions are resident and private at a measured call. -/
theorem keyResidentAtCall {h cursor e ret r im} (w : Wrapper) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall im e ret) (fp : Footprint v im) :
    AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space e.after.external)
      (w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.before).toNat) := by
  have deployment := deploymentAtCall reached endpoint call
  intro a inside
  have placed {range} (data : WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing range)
      (hit : inRange range a) :
      ∃ m page, (LinuxUserProofs.Memory.space e.after.external).mappingAt? a = some m ∧ m.backing = some page ∧
        m.kind = .privateAnonymous ∧ m.pagePermissions = {read := true, write := true} := by
    obtain ⟨m, p, find, back, _, kind, perms⟩ := data a hit
    exact ⟨m, p, find, back, kind, perms⟩
  rcases inside with output | stack | arena
  · exact placed (deployment.output fp) output
  · apply placed (deployment.stack w)
    have sp : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
    change _ ≤ a ∧ a < (stackPtr e.after).toNat-w.stackBudget+(w.stackBudget+8)
    exact ⟨stack.1, by have := stack.2; omega⟩
  · exact placed (deployment.arena w) arena

theorem keyResidentAtEntry {h cursor e ret r im} (w : Wrapper) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall im e ret) (fp : Footprint v im) :
    AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space e.after.external)
      (w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat) :=
  fun a hit => keyResidentAtCall w v reached endpoint call fp a (AesGcm.entryFootprint_subset call w hit)

theorem KeyReach.space {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ j r p k f g n m}
    (src : KeyCursor b watch f g n m r₀ p₀ k₀) (reach : KeyReach table inside b watch r₀ p₀ k₀ j r p k) :
    LinuxUserProofs.Memory.space k.external = LinuxUserProofs.Memory.space k₀.external := by
  induction reach with
  | entry => rfl
  | peer here other step ih =>
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    obtain peer | no := cur.solo.interleaving (fun _ _ => False) other step
    · exact peer.space.trans ih
    · exact no.elim
  | owned _ _ _ _ _ _ frame _ _ _ ih => exact (AesGcm.space_of_tables frame.tables).trans ih

/-- The raw and process memories agree with their respective entry bytes outside the
measured write footprint, across instructions, repeated iterations and peer decisions. -/
theorem KeyReach.byteOutside {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ j r p k f g n m}
    (src : KeyCursor b watch f g n m r₀ p₀ k₀) (reach : KeyReach table inside b watch r₀ p₀ k₀ j r p k)
    (a : BitVec 64) (away : ¬ inside a.toNat) :
    r.external[a]? = r₀.external[a]? ∧ p.external[a]? = p₀.external[a]? ∧
    LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space k.external) k.external.backing a.toNat =
      LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space k₀.external) k₀.external.backing a.toNat := by
  induction reach with
  | entry => exact ⟨rfl, rfl, rfl⟩
  | peer here other step ih =>
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    obtain peer | no := cur.solo.interleaving (fun _ _ => False) other step
    · exact ⟨ih.1, ih.2.1, by rw [peer.space, peer.backing]; exact ih.2.2⟩
    · exact no.elim
  | owned _ _ _ _ _ _ frame large small _ ih =>
    have untouch := fun wr member covers => away (frame.addresses wr member a covers)
    exact ⟨by rw [large, _root_.AesGcm.CFG.Lift.applyWrites_external_of_not_covers _ _ _ untouch]; exact ih.1,
      by rw [small, _root_.AesGcm.CFG.Lift.applyWrites_external_of_not_covers _ _ _ untouch]; exact ih.2.1,
      (frame.bytes _ away).trans ih.2.2⟩

/-- The process mapping at entry is readable at every byte that the decoded footprint permits
the instruction to write. This includes stores that leave the byte unchanged. -/
private theorem watchWritable {s r im inside} {v : EntryView s r} (fp : Footprint v im)
    (space : LinuxUserProofs.Memory.space s.external = v.space)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space s.external) inside)
    {a : BitVec 64} (low : a.toNat < 2^32) (written : inside a.toNat) : v.watch a := by
  obtain ⟨m, p, mapped, backing, kind, perm⟩ := resident _ written
  rw [space] at mapped
  have read : m.permissions.allows .read = true := by
    have h : m.permissions.read = true := by
      simpa [AddressSpace.Mapping.pagePermissions, kind, backing] using congrArg AddressSpace.Permissions.read perm
    simp [AddressSpace.Permissions.allows, h]
  exact fp.low _ low (by simp [AddressSpace.readByte?, AddressSpace.resolve, mapped, backing, read])

theorem KeyReach.watchedOperand {text} {table : BodyTable text} {inside b s r₀ im j r p k f g n m}
    (v : EntryView s r₀) (fp : Footprint v im)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space s.external) inside)
    (src : KeyCursor b v.watch f g n m r₀ (runnerRAM v) s)
    (reach : KeyReach table inside b v.watch r₀ (runnerRAM v) s j r p k)
    {a : BitVec 64} (low : a.toNat < 2^32) (apart : a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat)
    (present : p.external[a]?.isSome) : v.watch a := by
  by_cases touched : inside a.toNat
  · apply watchWritable fp _ resident low touched
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, src.solo.current, v.pid, v.vm]
  · rw [(reach.byteOutside src a touched).2.1] at present
    exact runnerRAM_operand present apart

end ProvableZdr.Gate.Proof.Crypto
