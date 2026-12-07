import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P08

/-! # The values of `gate_phase`'s two state-byte writers

```
402d77: c6 83 a0 30 10 00 01   movb $0x1, 0x1030a0(%rbx)
4032bb: c6 83 a0 30 10 00 03   movb $0x3, 0x1030a0(%rbx)
```

`rbx = 0x44e040` (the session) at both PCs, so each stores its immediate at `0x5510e0`, the state
byte. `writerValues_of`: after PID 1's step at `0x402d77` the state byte reads `1`, after its step
at `0x4032bb` it reads `3`.

* The step's backing store is the old one with the row's byte stores applied
  (`WriteCensus.fastStepExactBacking`); the census rows store the single byte `imm` at
  `rbx + 0x1030a0`.
* The state byte is readable in PID 1's space before the step (`gateBssReadable`), so its
  address resolves to a backing cell, and the stored byte reads back there
  (`gateByte_store_self`).

`rbx = 0x44e040` at the two PCs is `Sub.Kept.Session.rbx_session` (`rbxAtWriters`
below); `writerValues_of` takes it as the hypothesis
`rbxAt`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

/-- A single byte store at an address PID 1 reads in its own space reads back. -/
theorem gateByte_store_self {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {a : Nat} {v b : UInt8}
    (store : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing [(a, v)]})
    (present : Control.gateByte s a = some b) :
    Control.gateByte u a = some v := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      active.1, task, sid, vm]
  rw [chosen] at store
  unfold Control.gateByte at present ⊢
  rw [store]
  simp only [KernelData.task?] at task present ⊢
  simp only [KernelData.space?] at vm present ⊢
  simp only [task, bind, Option.bind, sid, vm] at present ⊢
  split at present
  · rename_i user
    simp only [user, ↓reduceIte]
    unfold AddressSpace.readByte? at present ⊢
    simp only [Cleanup.applyByteStores, List.foldl_cons, List.foldl_nil,
      LinuxUserProofs.Memory.writeByte, LinuxUserProofs.Memory.location]
    cases res : sp.resolve a with
    | none => simp [res] at present
    | some cell =>
      obtain ⟨mapping, page, off⟩ := cell
      have offEq : off = a % BackingStore.pageSize := by
        simp only [AddressSpace.resolve, Option.bind_eq_some_iff, Option.map_eq_some_iff] at res
        obtain ⟨_, _, _, _, eq⟩ := res
        exact (congrArg (fun x => x.2.2) eq).symm
      have inside : off < BackingStore.pageSize := by
        rw [offEq]; exact Nat.mod_lt _ (by decide)
      simp only [res, Option.map_some, bind, Option.bind] at present ⊢
      split at present
      · rename_i allowed
        simp only [allowed, ↓reduceIte,
          LinuxUserProofs.Memory.read_write _ _ _ _ _ _ inside inside]
      · cases present
  · cases present

/-- The census store row at a `movb $imm, 0x1030a0(%rbx)`, with `rbx = 0x44e040`: the state byte
reads `imm` after the step. -/
private theorem store_state {h s w i u es} (row : FastEffectSite) (imm : UInt8)
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es)
    (bytes : ∀ st, (row.effect st).writes.flatMap writeBytes =
      [((WriteCensus.gpr64 st 3 + 0x1030a0 + BitVec.ofNat 64 0).toNat, imm)])
    (rbx : s.regValue .rbx = 0x44e040) :
    Control.gateByte u 0x5510e0 = some imm := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := WriteCensus.fastStepExactBacking row m active pc run
  have reg : WriteCensus.gpr64 (attemptState s i.bits) 3 = 0x44e040 := by
    change s.regValue .rbx = 0x44e040
    exact rbx
  rw [bytes, reg] at ext
  have addr : ((0x44e040 : BitVec 64) + 0x1030a0 + BitVec.ofNat 64 0).toNat = 0x5510e0 := by
    decide
  rw [addr] at ext
  obtain ⟨ref, _, _⟩ := m.user active
  have readable : (Control.gateByte s 0x5510e0).isSome = true :=
    m.images.gateBssReadable (Option.get_mem ref.present) (by decide) (by decide)
  obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp readable
  exact gateByte_store_self m active ext byte

/-- **The values of `gate_phase`'s two state-byte writers** at one step, given `rbx` there. -/
theorem writerValues_at {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (rbx : (s.RIP.toNat = 0x402d77 ∨ s.RIP.toNat = 0x4032bb) → s.regValue .rbx = 0x44e040) :
    (s.RIP.toNat = 0x402d77 → Control.gateByte u 0x5510e0 = some 1) ∧
    (s.RIP.toNat = 0x4032bb → Control.gateByte u 0x5510e0 = some 3) := by
  refine ⟨fun pc => ?_, fun pc => ?_⟩
  · have rip : s.RIP = 0x402d77 := BitVec.eq_of_toNat_eq pc
    exact store_state F4011a0P06.row402d77 1 inv active rip run (fun _ => rfl) (rbx (.inl pc))
  · have rip : s.RIP = 0x4032bb := BitVec.eq_of_toNat_eq pc
    exact store_state F4011a0P08.row4032bb 3 inv active rip run (fun _ => rfl) (rbx (.inr pc))

/-- **The values of `gate_phase`'s two state-byte writers.** PID 1's step at `0x402d77` leaves
state byte `1`, its step at `0x4032bb` leaves state byte `3`.

`rbxAt` is `Sub.Kept.Session.rbx_session` at the two PCs (`rbxAtWriters`), taken as a
hypothesis here. -/
theorem writerValues_of
    (rbxAt : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      (s.RIP.toNat = 0x402d77 ∨ s.RIP.toNat = 0x4032bb) → s.regValue .rbx = 0x44e040) :
    ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      Engine.step P s (.run i) = .next u es →
      (s.RIP.toNat = 0x402d77 → Control.gateByte u 0x5510e0 = some 1) ∧
      (s.RIP.toNat = 0x4032bb → Control.gateByte u 0x5510e0 = some 3) := by
  intro h s w i u es inv active run
  exact writerValues_at inv active run (rbxAt inv active)

end ProvableZdr.Gate.Proof.Pid1Entries.State
