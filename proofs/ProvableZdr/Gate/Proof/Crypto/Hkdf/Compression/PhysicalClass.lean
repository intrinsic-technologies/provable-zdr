import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.ReadRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guarded
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import Hkdf.Proofs.Common.SHA256.Compression.Prefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.InputAliases

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

inductive ReadBasis (x : ScalarLoad) : Prop where
  | stack (off : Nat) (bound : off+x.bits/8 ≤ 288)
      (address : ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off)
  | input (g : BitVec 5) (off : Nat) (bound : off+x.bits/8 ≤ 64) (alias : inputAlias x.pc = some g)
      (address : ∀ r : RamState, x.addr r = (Operand.reg g : Operand 64).read r + BitVec.ofNat 64 off)

theorem ReadBasis.watched {x r start j} {watch : BitVec 64 → Prop} (basis : ReadBasis x)
    (ip : r.RIP = x.pc) (sp : stackPtr r = stackPtr start) (ptr : InputPointers start Safety.positions j r)
    (stack : ∀ t < 288, watch (stackPtr start + BitVec.ofNat 64 t))
    (input : ∀ t < 64, watch (start.regValue .rsi + BitVec.ofNat 64 t)) :
    ∀ t < x.bits/8, watch (x.addr r + BitVec.ofNat 64 t) := by
  intro t ht
  cases basis with
  | stack off limit addr =>
    rw [addr,sp,BitVec.add_assoc,← BitVec.ofNat_add]
    exact stack _ (by omega)
  | input g off limit alias addr =>
    obtain ⟨p,found,rip,kept⟩ := ptr
    have member := inputAlias_present (List.mem_of_getElem? found) (g := g) (by rw [rip,ip]; exact alias)
    rw [addr,kept g member,BitVec.add_assoc,← BitVec.ofNat_add]
    exact input _ (by omega)

private def plain {n} : StoreOp n → Bool
  | .move _ | .add _ => true
  | _ => false

def storeAt (pc : BitVec 64) := (HkdfBody.scalarStoreAt? pc).any (fun x => plain x.op)

inductive PhysicalClass {text} (table : BodyTable text) (pc : BitVec 64) : Prop where
  | registers (row : RegisterRow table pc)
  | store (x : ScalarStore) (row : x.Registered table) (ip : pc = x.pc)
      (inputs : ∀ (s : RamState) (k : LinuxUser.KernelState), x.FlagInputEq s k)
  | read (x : ScalarLoad) (op : ReadOp) (row : ReadRow table x op) (ip : pc = x.pc) (basis : ReadBasis x)

theorem classOfStore {pc} (found : storeAt pc = true) : PhysicalClass HkdfBody.table pc := by
  cases lookup : HkdfBody.scalarStoreAt? pc with
  | none => simp [storeAt,lookup] at found
  | some x =>
    obtain ⟨ip,row⟩ := HkdfBody.scalarStoreAt_registered lookup
    refine .store x row ip.symm ?_
    intro s k
    cases op : x.op <;> simp_all [storeAt,plain,ScalarStore.FlagInputEq,ScalarStore.flagInput]

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
