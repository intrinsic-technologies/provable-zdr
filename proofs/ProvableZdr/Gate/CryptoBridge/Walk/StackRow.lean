import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep

namespace ProvableZdr.Gate.CryptoBridge.StackRow
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- An ordinary instruction whose two guards and two effects match the decoded row. -/
structure Matched {text} (table : BodyTable text) (pc : BitVec 64)
    (raw : RamState → Prop) (linux : KernelState → Prop)
    (bare : RamState → Effect) (process : KernelState → Effect) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = raw ∧ row.guard = linux ∧ row.ramEffect = bare ∧ row.effect = process ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {pc raw linux bare process row}
    (found : table.lookup pc.toNat = some row)
    (shape : (row.ramGuard, row.guard, row.ramEffect, row.effect) = (raw, linux, bare, process))
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Matched table pc raw linux bare process := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, free⟩, len⟩ := encoding
  simp only [Prod.mk.injEq] at shape
  obtain ⟨rg, kg, re, ke⟩ := shape
  refine ⟨row, found, ?_, rg, kg, re, ke, free, len⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

/-- Read the eight watched bytes of a stack operand or linked pointer slot on
both RAMs and the selected process, with first-try read access on Linux. -/
theorem readWord {text} {table : BodyTable text} {inside b im initial origin j r p k}
    {v : EntryView origin initial} (fp : Footprint v im)
    (here : KeyReach table inside b v.watch initial (runnerRAM v) origin j r p k)
    (big : Ascon.AtCPU v.watch r k) (small : Ascon.AtCPU v.watch p k) {a : BitVec 64}
    (readable : MemReadable r a 8) (watch : ∀ j < 8, v.watch (a + BitVec.ofNat 64 j)) :
    MemReadable p a 8 ∧ a.toNat + 8 ≤ 2^47 ∧ Accessible .Memory_Read k.external a 8 ∧
      memLoad r.external a 64 = memLoad k.external a 64 ∧ memLoad p.external a 64 = memLoad k.external a 64 := by
  have low := Nat.le_trans readable.low (show 2^32 ≤ 2^47 by decide)
  exact ⟨(here.rawPermissions fp a 8).1.mp readable, low, AesGcm.read_of_watch big.bytes a 8 low watch,
    big.bytes.load a 64 watch, small.bytes.load a 64 watch⟩

end ProvableZdr.Gate.CryptoBridge.StackRow
