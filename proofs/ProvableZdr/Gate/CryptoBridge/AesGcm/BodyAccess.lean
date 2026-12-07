import ProvableZdr.Gate.CryptoBridge.AesGcm.WrapperWrites
import ProvableZdr.Gate.CryptoBridge.AesGcm.Provider

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.Helpers X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program Proof Spec.Gate
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- The complete write footprint is resident in private, readable and writable
pages of PID 1. Store addresses can use the output, callee stack or crypto arena. -/
def ResidentFootprint (space : AddressSpace) (inside : Nat → Prop) : Prop :=
  ∀ a, inside a → ∃ m page, space.mappingAt? a = some m ∧ m.backing = some page ∧
    m.kind = .privateAnonymous ∧ m.pagePermissions = {read := true, write := true}

theorem resident_at_call {h cursor e ret r} (v : Crypto.EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall .aesGcm e ret) (fp : Crypto.Footprint v .aesGcm) (w : Wrapper) :
    ResidentFootprint (LinuxUserProofs.Memory.space e.after.external)
      (w.writeFootprint (CryptoImage.aesGcm.output e.after) (reg e.after .rsp) (reg e.before .rsp)) := by
  have deploy := Crypto.deploymentAtCall reached endpoint call
  intro a inside
  have mapped {region} (data : Crypto.WritableData (LinuxUserProofs.Memory.space e.after.external)
      e.after.external.backing region) (atRange : inRange region a) := data a atRange
  obtain ⟨m, page, addr, back, _, anon, perm⟩ : ∃ m page,
      (LinuxUserProofs.Memory.space e.after.external).mappingAt? a = some m ∧ m.backing = some page ∧
      page < e.after.external.backing.nextPage ∧ m.kind = .privateAnonymous ∧
      m.pagePermissions = {read := true, write := true} := by
    rcases inside with output | stack | arena
    · exact mapped (deploy.output fp) output
    · apply mapped (deploy.stack w)
      have sp : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
      change reg e.after .rsp - w.stackBudget ≤ a ∧ a < reg e.after .rsp - w.stackBudget + (w.stackBudget + 8)
      exact ⟨stack.1, by have hi := stack.2; omega⟩
    · exact mapped (deploy.arena w) arena
  exact ⟨m, page, addr, back, anon, perm⟩

theorem ResidentFootprint.after_owned {inside s u}
    (before : ResidentFootprint (LinuxUserProofs.Memory.space s.external) inside)
    (tables : KernelTables s u) : ResidentFootprint (LinuxUserProofs.Memory.space u.external) inside :=
  space_of_tables tables ▸ before

theorem ResidentFootprint.after_peer {inside s u}
    (before : ResidentFootprint (LinuxUserProofs.Memory.space s.external) inside)
    (peer : SameProcessView s u) : ResidentFootprint (LinuxUserProofs.Memory.space u.external) inside :=
  peer.space ▸ before

/-- Derive Linux first-attempt write and read access from the actual store
operand, including a store whose value equals the preexisting byte. -/
theorem ResidentFootprint.operand {inside k} (resident : ResidentFootprint (LinuxUserProofs.Memory.space k) inside)
    {effect : Effect} (bounds : ∀ wr ∈ effect.writes, ∀ a, wr.component.Covers a → inside a.toNat)
    {wr addr n} (member : wr ∈ effect.writes) (dest : wr.component = .mem addr n)
    (low : addr.toNat + n ≤ 2^47) : Accessible .Memory_Write k addr n ∧ Accessible .Memory_Read k addr n := by
  have mapped (j : Nat) (hj : j < n) := resident (addr + BitVec.ofNat 64 j).toNat
    (bounds wr member _ (dest ▸ (show (Component.mem addr n).Covers (addr + BitVec.ofNat 64 j)
      from ⟨j, hj, rfl⟩)))
  have offset (j : Nat) (hj : j < n) : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small]
  constructor <;> intro j hj <;> obtain ⟨m, _, lookup, _, _, rwPerm⟩ := mapped j hj <;>
    exact ⟨m, offset j hj ▸ lookup, by rw [rwPerm]; rfl⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
