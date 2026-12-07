import ProvableZdr.Gate.Proof.Crypto.Memory
import AesGcm.Gate

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs Prelude X86
open AesGcm.Spec.Program

/-- A RAM snapshot of the selected gate's registers and watched readable addresses.
The process lookup remains explicit because gate observations select PID 1. -/
structure EntryView (s : KernelState) (r : Machine.RamState) where
  task : Task
  space : AddressSpace
  watch : BitVec 64 → Prop
  pid : s.external.task? pid1 = some task
  vm : s.external.space? task.space = some space
  rip : r.RIP = s.RIP
  gpr : r.GPR = s.GPR
  direction : r.RFLAGS.DF = s.RFLAGS.DF
  bytes : Bridge.Bytes watch r.external space s.external.backing

theorem EntryView.registers {s r} (v : EntryView s r) (reg : Syntax.Reg) : r.regValue reg = s.regValue reg :=
  congrArg (fun g => g[reg.fin.val]) v.gpr

def EntryView.Covers {s r} (v : EntryView s r) (region : MemoryRegion) : Prop :=
  ∀ i : Fin region.size, v.watch (BitVec.ofNat 64 (region.start + i.val))

theorem EntryView.hasBytes {s r} (v : EntryView s r) {a : X86.Syntax.Reg} {bs : ByteArray}
    (reads : bytesAt s (reg s a) bs) (covers : v.Covers (registerRegion r a bs.size)) :
    (registerRegion r a bs.size).HasBytes r.external bs := by
  simpa [registerRegion, reg, v.registers] using hasBytes_of_bytesAt v.pid v.vm reads v.bytes
    (by simpa [EntryView.Covers, registerRegion, reg, v.registers] using covers)

theorem EntryView.allocated {s r} (v : EntryView s r) {region : MemoryRegion}
    (covers : v.Covers region) : region.Allocated r.external := by
  intro a member
  obtain ⟨lo, hi⟩ := member
  let i : Fin region.size := ⟨a.toNat - region.start, by omega⟩
  have ea : BitVec.ofNat 64 (region.start + i.val) = a := by
    rw [show region.start + i.val = a.toNat by dsimp [i]; omega]
    simp
  have watched := covers i
  rw [ea] at watched
  obtain ⟨_, _, _, _, byte⟩ := v.bytes a watched
  exact ⟨_, byte⟩

/-- Geometry of a gate argument, independent of its payload. -/
structure ReadRegion {s r} (v : EntryView s r) (region : MemoryRegion) : Prop where
  nonzero : region.start ≠ 0
  bounded : region.Bounded
  covers : v.Covers region

private theorem validInput {s r} (v : EntryView s r) {a : Syntax.Reg} {b : ByteArray}
    (location : ReadRegion v (registerRegion r a b.size)) (read : bytesAt s (reg s a) b) :
    ValidInput (registerRegion r a b.size) r.external b :=
  ⟨location.nonzero, location.bounded, v.hasBytes read location.covers⟩

/-- The machine-level parts of a reached AES call. The gate proof must place
these regions. Their contents follow from the registers and mapped input bytes. -/
structure GcmLayout {s r} (v : EntryView s r) (routine : Routine) (aad : ByteArray)
    (capacity stackArgs : Nat) : Prop where
  df : DirectionFlagUnset r
  image : ProgramLoaded r
  key : ReadRegion v (keyRegion r 16)
  nonce : ReadRegion v (nonceRegion r)
  associated : ReadRegion v (associatedDataRegion r aad)
  output : ReadRegion v (InPlace.outputRegion r capacity)
  stack : Stack.Valid r routine.minStackBytes
  separate : MemorySeparation r [keyRegion r 16, nonceRegion r, associatedDataRegion r aad]
    [InPlace.outputRegion r capacity] routine.minStackBytes stackArgs
  ret : ValidReturnAddress r

private theorem validBuffer {s r} (v : EntryView s r) {b : ByteArray} {capacity : Nat}
    (len : b.size ≤ capacity) (location : ReadRegion v (InPlace.outputRegion r capacity))
    (data : bytesAt s (reg s .r8) b) : InPlace.ValidBuffer r b capacity := by
  refine ⟨⟨location.nonzero, location.bounded, v.allocated location.covers⟩, len, v.hasBytes data ?_⟩
  exact fun i => location.covers ⟨i.val, Nat.lt_of_lt_of_le i.isLt len⟩

theorem gcmOpenEntryAt {s r} (v : EntryView s r) {k iv aad input : ByteArray}
    (pc : s.RIP.toNat = 0x30001240) (args : GcmArgs s k iv aad input)
    (layout : GcmLayout v aes128gcmDecryptInPlace aad input.size 8) :
    InPlace.ValidCall aes128gcmDecryptInPlace r ⟨k.data, args.1⟩ ⟨iv.data, args.2.1⟩
      aad input input.size input.size := by
  obtain ⟨hk, hi, key, nonce, ad, lenA, data, lenD⟩ := args
  refine ⟨layout.df, layout.image, ?_, ?_, ?_, ?_, ?_, validInput v layout.associated ad,
    validBuffer v (Nat.le_refl _) layout.output data, layout.stack, layout.separate, layout.ret⟩
  · apply BitVec.toNat_inj.mp
    rw [v.rip, pc]
    rfl
  · simpa [v.registers, reg] using lenA
  · simpa [v.registers, reg] using lenD
  · change ValidInput (registerRegion r .rdi 16) r.external k
    rw [← hk]
    exact validInput v (by simpa only [hk, keyRegion] using layout.key) key
  · change ValidInput (registerRegion r .rsi 12) r.external iv
    rw [← hi]
    exact validInput v (by simpa only [hi, nonceRegion] using layout.nonce) nonce

theorem gcmSealEntryAt {s r} (v : EntryView s r) {k iv aad plain : ByteArray}
    (pc : s.RIP.toNat = 0x30001380) (args : GcmArgs s k iv aad plain)
    (layout : GcmLayout v aes128gcmEncryptInPlace aad (plain.size+16) 16)
    (capacity : ValidStackArgument r (plain.size+16)) :
    InPlace.ValidCapacityCall aes128gcmEncryptInPlace r ⟨k.data, args.1⟩ ⟨iv.data, args.2.1⟩
      aad plain (plain.size+16) := by
  obtain ⟨hk, hi, key, nonce, ad, lenA, data, lenD⟩ := args
  refine ⟨layout.df, layout.image, ?_, ?_, ?_, capacity, ?_, ?_, validInput v layout.associated ad,
    validBuffer v (by omega) layout.output data, layout.stack, layout.separate, layout.ret⟩
  · apply BitVec.toNat_inj.mp
    rw [v.rip, pc]
    rfl
  · simpa [v.registers, reg] using lenA
  · simpa [v.registers, reg] using lenD
  · change ValidInput (registerRegion r .rdi 16) r.external k
    rw [← hk]
    exact validInput v (by simpa only [hk, keyRegion] using layout.key) key
  · change ValidInput (registerRegion r .rsi 12) r.external iv
    rw [← hi]
    exact validInput v (by simpa only [hi, nonceRegion] using layout.nonce) nonce

end ProvableZdr.Gate.Proof.Crypto
