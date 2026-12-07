import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCopy
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyFrame
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem observedWatch {s r im bytes} {ptr : BitVec 64} (v : EntryView s r) (fp : Footprint v im)
    (read : bytesAt s ptr.toNat bytes) (low : ptr.toNat + bytes.size < 2^32) :
    ∀ j < bytes.size, v.watch (ptr + BitVec.ofNat 64 j) := by
  unfold bytesAt memory at read
  simp only [v.pid,v.vm,bind,Option.bind] at read
  let xs := (v.space.readPrefix s.external.backing .read ptr.toNat bytes.size).bytes
  have contents : octets xs = bytes := by
    change (do guard (xs.length == bytes.size); pure (octets xs)) = some bytes at read
    by_cases size : xs.length = bytes.size
    · simpa [size,guard] using read
    · simp [size,guard,failure] at read
  have full : (v.space.readPrefix s.external.backing .read ptr.toNat bytes.data.toList.length).bytes = bytes.data.toList := by
    simpa [xs,octets] using congrArg (fun b : ByteArray => b.data.toList) contents
  intro j hj
  have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have addr : (ptr + BitVec.ofNat 64 j).toNat = ptr.toNat+j := by
    rw [BitVec.toNat_add_of_lt (by rw [small]; omega),small]
  apply fp.low _ (by rw [addr]; omega)
  rw [addr]
  exact Option.isSome_iff_exists.mpr ⟨_,((readPrefix_bytes _ _).mp full ⟨j,by simpa using hj⟩).2⟩

/-- The actual memcpy source is the original observed 32-byte PRK. -/
theorem expandShortOperands {e ret initial args} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (obs : expandOp.observed e.after args) (machine : MachineReady initial)
    (valid : expandOp.valid initial args) (fp : Footprint v .hkdf) :
    ∃ c : ShortCopy initial (returnBoundary initial) args.prk 37 (stackPtr initial - 760),
      (∀ j < args.prk.size, v.watch (rsi.read c.copy + BitVec.ofNat 64 j)) ∧
      ∀ a, (Component.mem (rdi.read c.copy) args.prk.size).Covers a → frame .expand e a.toNat := by
  obtain ⟨_,s,source,first,_,_,_,invoked,ctx,sp,_,_⟩ := expandKeyInvocationSource v call obs machine valid
  have len : args.prk.size = 32 := obs.2.1
  obtain ⟨c,_,src⟩ := shortCopySource (first.trans invoked) ctx (by omega)
  have base : Key.blockAddress s = stackPtr initial - 760 := by rw [Key.blockAddress,sp,BitVec.sub_sub]; rfl
  rw [← base]
  refine ⟨c,?_,?_⟩
  · have addr : rsi.read c.copy = e.after.regValue .rdi := src.trans (source.trans (v.registers .rdi))
    have low : (rsi.read c.copy).toNat + args.prk.size < 2^32 := c.pre.inputBounded
    rw [addr] at low ⊢
    exact observedWatch v fp obs.2.2.1 low
  · intro a hit
    have addr : rdi.read c.copy = stackPtr initial - 760 := c.dest.trans base
    exact stackBytesInsideEntry (im := .hkdf) .expand v (stackOfValid .expand valid) (offset := 760) (by decide)
      (by omega : args.prk.size ≤ 760) (addr ▸ hit)

/-- Explicit salts use the observed bytes at RCX. The absent-salt branch
reads the 32 initialized bytes at the wrapper's stack offset 224. -/
theorem extractShortOperands {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (obs : extractOp.observed e.after args) (machine : MachineReady initial)
    (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    ∃ c : ShortCopy initial (returnBoundary initial) key 41 (stackPtr initial - 904),
      (∀ j < key.size, v.watch (rsi.read c.copy + BitVec.ofNat 64 j)) ∧
      ∀ a, (Component.mem (rdi.read c.copy) key.size).Covers a → frame .extract e a.toNat := by
  let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
  change key.size ≤ 64 at fits
  obtain ⟨_,s,source,first,_,_,_,invoked,ctx,sp,_,_⟩ := extractKeyInvocationSource v call machine valid
  obtain ⟨c,_,src⟩ := shortCopySource (first.trans invoked) ctx fits
  have base : Key.blockAddress s = stackPtr initial - 904 := by rw [Key.blockAddress,sp,BitVec.sub_sub]; rfl
  rw [← base]
  refine ⟨c,?_,?_⟩
  · have addr : rsi.read c.copy = (if args.salt.isEmpty then stackPtr initial - 224 else initial.regValue .rcx) :=
      src.trans source
    have low : (rsi.read c.copy).toNat + key.size < 2^32 := c.pre.inputBounded
    by_cases empty : args.salt.isEmpty = true
    · have srcPtr : rsi.read c.copy = stackPtr initial - 224 := addr.trans (if_pos empty)
      obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
      obtain ⟨_,_,cursor⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
      intro j hj
      apply ScalarStore.watchFootprint fp cursor (keyResidentAtCall .extract v dep ep call fp)
      · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        change j < key.size at hj
        omega
      · rw [srcPtr]
        exact stackBytesInside .extract v call (stackOfValid .extract valid) (offset := 224) (by decide)
          (by omega : key.size ≤ 224+8) ⟨j,hj,rfl⟩
    · have srcPtr : rsi.read c.copy = e.after.regValue .rcx := (addr.trans (if_neg empty)).trans (v.registers .rcx)
      have size : key = args.salt := by simp [key,empty,Standard.saltKey]
      have read := obs.2.2.2
      rw [if_neg empty] at read
      rw [srcPtr,size] at low
      change ∀ j < key.size, v.watch (rsi.read c.copy + BitVec.ofNat 64 j)
      rw [srcPtr,size]
      exact observedWatch v fp read low
  · intro a hit
    have addr : rdi.read c.copy = stackPtr initial - 904 := c.dest.trans base
    exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract valid) (offset := 904) (by decide)
      (Nat.le_trans fits (by decide) : key.size ≤ 904) (addr ▸ hit)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
