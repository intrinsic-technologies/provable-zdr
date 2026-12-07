import Hkdf.Proofs.NewExpand.Calls

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Invariants common to all rounds, including rounds with no info slices. -/
structure BodyPre [Bindings] (s : RamState) (boundary : ReturnBoundary)
    (key : ByteArray) (length : Nat) : Prop where
  call : CallPre s boundary 0x2000f250 #v[registerRegion s .rdi 144] #v[] 2264
  keySize : 32 ≤ key.size
  hmac : HmacAt s (s.regValue .rdi) key ByteArray.empty
  lengthArg : (s.regValue .r8).toNat = length
  stackSeparation : MemorySeparation #v[Stack.region s 2264] [registerRegion s .rdi 144]
  output : 0 < length → length ≤ 8160 → ValidOutput s.external (registerRegion s .rcx length)
  separation : 0 < length → length ≤ 8160 →
    MemorySeparation #v[registerRegion s .rcx length, Stack.region s 2264] [registerRegion s .rdi 144]

theorem BodyPre.entryPre [Bindings] {s : RamState} {boundary : ReturnBoundary}
    {key : ByteArray} {length : Nat} (pre : BodyPre s boundary key length) : ExpandEntryPre s boundary length :=
  ⟨{ pre.call with readsBounded := by simp, readsAllocated := by simp }, pre.lengthArg⟩

/-- One descriptor at the current cursor. The body can move the cursor
independently of RSI, which retains the first descriptor's address on entry. -/
structure SlicePre [Bindings] (s : RamState) (boundary : ReturnBoundary) (key bytes : ByteArray)
    (pointer address : BitVec 64) (length : Nat) : Prop extends BodyPre s boundary key length where
  tableBound : (⟨address.toNat, 16⟩ : MemoryRegion).Bounded
  tableAllocated : (⟨address.toNat, 16⟩ : MemoryRegion).Allocated s.external
  pointerWord : (⟨address.toNat, 8⟩ : MemoryRegion).Word64At s.external pointer
  lengthWord : (⟨address.toNat + 8, 8⟩ : MemoryRegion).Word64At s.external (BitVec.ofNat 64 bytes.size)
  lengthFits : bytes.size < 2^64
  infoBytes : 0 < length → length ≤ 8160 → ValidInput s.external ⟨pointer.toNat, bytes.size⟩ bytes
  sliceSeparation : 0 < length → length ≤ 8160 →
    MemorySeparation #v[registerRegion s .rcx length, Stack.region s 2264]
      [⟨address.toNat, 16⟩, ⟨pointer.toNat, bytes.size⟩]

structure ArrayPre [Bindings] (s : RamState) (boundary : ReturnBoundary) (key : ByteArray)
    (info : Array Input) (length : Nat) : Prop extends BodyPre s boundary key length where
  count : (s.regValue .rdx).toNat = info.size
  tableBound : 0 < length → length ≤ 8160 → 0 < info.size →
    (registerRegion s .rsi (16 * info.size)).Bounded
  slice : 0 < length → length ≤ 8160 → ∀ i : Fin info.size,
    SlicePre s boundary key info[i].bytes info[i].address
      (s.regValue .rsi + BitVec.ofNat 64 (16 * i.val)) length

instance [Bindings] {s : RamState} {b : ReturnBoundary} {k i : ByteArray} {p a : BitVec 64} {n : Nat} :
    CoeOut (SlicePre s b k i p a n) (BodyPre s b k n) := ⟨SlicePre.toBodyPre⟩

instance [Bindings] {s : RamState} {b : ReturnBoundary} {k : ByteArray} {i : Array Input} {n : Nat} :
    CoeOut (ArrayPre s b k i n) (BodyPre s b k n) := ⟨ArrayPre.toBodyPre⟩

end Hkdf.Proofs.NewExpand
