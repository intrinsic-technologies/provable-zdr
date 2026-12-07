import ProvableZdr.Gate.Contracts.CallSetup.P256Result
import P256.Proofs.PublicPoint.Order.Ecdh

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto Standards.SECG.ECC

/-- A SysV P-256 slice described by the pointer and length words in the phase frame. -/
structure P256Slice (s : LinuxUser.KernelState) (i addr : Nat) (data : ByteArray) : Prop where
  address : addr < 2^64
  pointer : wordAt s (reg s .rdi + 8*i) addr
  length : wordAt s (reg s .rdx + 8*i) data.size
  payload : bytesAt s addr data

private theorem oneSlice {s a bs} (slice : P256Slice s 0 a bs) :
    slicesAt s (reg s .rdi) (reg s .rdx) [bs] := by
  intro i b idx
  cases i with
  | zero =>
    obtain rfl : bs = b := by simpa using idx
    exact ⟨a, slice.address, slice.pointer, slice.length, slice.payload⟩
  | succ i => simp at idx

/-- The two public-key sites can present the actual scalar accepted by the
earlier validation return. The descriptor includes its copied payload bytes. -/
theorem public_observed {s a bs} (slice : P256Slice s 0 a bs)
    (arity : reg s .rsi = 1) (capacity : reg s .r8 = 73) (heap : wordAt s (reg s .rsp+8) 0)
    (accepted : (Hpke.publicKey bs).isSome)
    (size : bs.size = 32) : publicOp.observed s bs :=
  ⟨⟨arity, oneSlice slice, capacity, heap⟩, size, accepted⟩

theorem sec1_observed {s a bs} (slice : P256Slice s 0 a bs)
    (arity : reg s .rsi = 1) (capacity : reg s .r8 = 73) (heap : wordAt s (reg s .rsp+8) 0)
    (size : bs.size = 65) (uncompressed : bs.data[0]? = some 4) : sec1Op.observed s bs :=
  ⟨⟨arity, oneSlice slice, capacity, heap⟩, size, uncompressed⟩

/-- Construct the observed ECDH pair at its entry from the two successful
earlier returns and the two concrete slices passed by the gate. -/
theorem ecdh_observed {s a b sk enc}
    (scalar : P256Slice s 0 a sk) (peer : P256Slice s 1 b enc)
    (arity : reg s .rsi = 2) (capacity : reg s .r8 = 73) (heap : wordAt s (reg s .rsp+8) 0)
    (accepted : (Hpke.publicKey sk).isSome)
    (peerAccepted : (Points.decodePublicKey Hpke.domain (fun _ => none) enc).isSome) :
    ecdhOp.observed s (sk, enc) := by
  obtain ⟨q, decoded⟩ := Option.isSome_iff_exists.mp peerAccepted
  have scalarAccepted : (Keys.decodeSecret Hpke.domain sk).isSome := by
    cases hs : Keys.decodeSecret Hpke.domain sk with
    | none => simp [Hpke.publicKey, Keys.publicKey, hs] at accepted
    | some d => rfl
  obtain ⟨d, hs⟩ := Option.isSome_iff_exists.mp scalarAccepted
  refine ⟨⟨arity, ?_, capacity, heap⟩, P256.Proofs.PublicPoint.Order.dh_isSome hs decoded⟩
  intro i bs idx
  cases i with
  | zero =>
    obtain rfl : sk = bs := by simpa using idx
    exact ⟨a, scalar.address, scalar.pointer, scalar.length, scalar.payload⟩
  | succ i => cases i with
    | zero =>
      obtain rfl : enc = bs := by simpa using idx
      exact ⟨b, peer.address, peer.pointer, peer.length, peer.payload⟩
    | succ i => simp at idx

end ProvableZdr.Gate.Proof.CallSetup
