import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guard
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Spec.Program Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

/-- Upgrade the compression store trace with the registered physical guards
and readiness of the deterministic machine at each tick. -/
theorem guardedTraceOf (guards : ∀ ins ∈ Decoded.instructions, GuardLink ins)
    {start : RamState} {b hash block} (ready : ReadyToStep start) (loaded : ProgramLoaded start)
    (outside : ¬ InProgram b.rip) (pre : BlockPre start hash block) :
    _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b start Decoded.instructions.length
      ((Component.mem (stackPtr start) 288).Covers) := by
  intro j within
  let ins := Decoded.instructions[j]
  have whereAt : Decoded.instructions[j]? = some ins := List.getElem?_eq_getElem within
  have member := List.mem_of_getElem? whereAt
  obtain ⟨r, path, facts⟩ := compressionPrefix ready loaded outside pre whereAt
  obtain ⟨model, obs, rip, grows, access⟩ := facts.access
  obtain ⟨row, found, guard⟩ := guards ins member
  have pc : r.RIP = ins.address := rip.symm.trans ((registered ins member).1 _ _ access)
  have atActual : HkdfBody.table.lookup r.RIP.toNat = some row := pc ▸ found
  have raw := guard _ _ _ obs rip grows access
  obtain ⟨writes, decoded, bound⟩ := ((storeTrace ready loaded outside pre) j within).atState path
  cases Option.some.inj (decoded.symm.trans (BodyTable.ramWrites_of_lookup atActual))
  exact ⟨r, path, _, by simp [BodyTable.guardedRamWrites?, atActual, facts.ready, raw], bound⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
