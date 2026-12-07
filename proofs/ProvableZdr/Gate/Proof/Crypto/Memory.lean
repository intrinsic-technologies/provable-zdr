import ProvableZdr.Gate.Proof.Crypto.Observed
import LinuxUserProofs.Bridge.Memory
import Prelude.Memory.Region

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs Prelude

/-- The observation used by the gate is an all-or-nothing read of the requested
range. A complete read identifies the mapped byte at every offset. -/
theorem readPrefix_bytes {space : AddressSpace} {backing : BackingStore} (xs : List UInt8) (a : Nat) :
    (space.readPrefix backing .read a xs.length).bytes = xs ↔
      ∀ i : Fin xs.length, AddressSpace.isUserAddress (a+i) = true ∧
        space.readByte? backing .read (a+i) = some xs[i] := by
  induction xs generalizing a with
  | nil => simp [AddressSpace.readPrefix]
  | cons x xs ih =>
    constructor
    · intro full
      have good : AddressSpace.isUserAddress a = true := by
        cases v : AddressSpace.isUserAddress a <;> simp_all [AddressSpace.readPrefix]
      cases hb : space.readByte? backing .read a with
      | none => simp [AddressSpace.readPrefix, good, hb] at full
      | some y =>
        simp only [List.length_cons, AddressSpace.readPrefix, good, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hb, List.cons.injEq] at full
        obtain ⟨rfl, rest⟩ := full
        exact Fin.cases (by simpa using And.intro good hb)
          (fun i => by simpa [Nat.add_assoc, Nat.add_comm 1] using (ih (a+1)).mp rest i)
    · intro all
      have ⟨good,hb⟩ := all 0
      simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero] at good hb
      have rest := (ih (a+1)).mpr (fun i => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using all i.succ)
      simp [AddressSpace.readPrefix, good, hb, rest]

private theorem readByte_eq {space : AddressSpace} {backing : BackingStore} {a : Nat} {b : UInt8}
    (found : space.readByte? backing .read a = some b) : LinuxUserProofs.Memory.byte space backing a = b := by
  unfold AddressSpace.readByte? at found
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases h : space.resolve a with
  | none => simp [h] at found
  | some v =>
    obtain ⟨m, p, o⟩ := v
    simp [h] at found ⊢
    exact found.2

/-- Convert the LinuxUser observation of argument bytes to the RAM predicate
used by the AES-GCM and HKDF call validators. P-256 uses the same region predicate. -/
theorem hasBytes_of_bytesAt {k : KernelState} {a : Nat} {data : ByteArray}
    {task : Task} {space : AddressSpace} {ram : X86.Machine.Ram} {watch : BitVec 64 → Prop}
    (pid : k.external.task? pid1 = some task) (vm : k.external.space? task.space = some space)
    (bytes : bytesAt k a data) (obs : Bridge.Bytes watch ram space k.external.backing)
    (covered : ∀ i : Fin data.size, watch (BitVec.ofNat 64 (a+i))) :
    (⟨a, data.size⟩ : MemoryRegion).HasBytes ram data := by
  unfold bytesAt memory at bytes
  simp only [pid, vm, bind, Option.bind] at bytes
  let xs := (space.readPrefix k.external.backing .read a data.size).bytes
  have contents : octets xs = data := by
    by_cases h : xs.length = data.size
    · change (do guard (xs.length == data.size); pure (octets xs)) = some data at bytes
      simpa [h, guard] using bytes
    · change (do guard (xs.length == data.size); pure (octets xs)) = some data at bytes
      simp [h, guard, failure] at bytes
  have listEq : xs = data.data.toList := by simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) contents
  have full : (space.readPrefix k.external.backing .read a data.data.toList.length).bytes = data.data.toList := by
    simpa [xs] using listEq
  refine ⟨rfl, ?_⟩
  intro i
  have ⟨low, read⟩ := (readPrefix_bytes data.data.toList a).mp full ⟨i.val, by simpa using i.isLt⟩
  have bound : a + i.val < 2^64 := by
    have hl : a + i.val < AddressSpace.userAddressLimit := of_decide_eq_true low
    exact Nat.lt_trans hl (by decide +kernel)
  obtain ⟨_, _, _, _, agree⟩ := obs _ (covered i)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at agree
  simpa [readByte_eq read, ByteArray.getElem_eq_getElem_data] using agree

end ProvableZdr.Gate.Proof.Crypto
