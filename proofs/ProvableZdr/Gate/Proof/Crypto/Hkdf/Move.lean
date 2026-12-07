import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreReached

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 CryptoBridge

def moveAt (pc : BitVec 64) : Bool :=
  (HkdfBody.scalarStoreAt? pc).any (fun x => match x.op with | .move _ => true | _ => false)

theorem registeredMove {pc} (hit : moveAt pc = true) :
    ∃ (x : ScalarStore) (src : StoreSource x.bits), x.Registered HkdfBody.table ∧ pc = x.pc ∧ x.op = .move src := by
  cases lookup : HkdfBody.scalarStoreAt? pc with
  | none => simp [moveAt, lookup] at hit
  | some x =>
    obtain ⟨pos, registered⟩ := HkdfBody.scalarStoreAt_registered lookup
    cases op : x.op with
    | move src => exact ⟨x, src, registered, pos.symm, op⟩
    | _ => simp [moveAt, lookup, op] at hit

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
