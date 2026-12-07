import Hkdf.Proofs.Common.SHA256.Compression.Prefix
import ProvableZdr.Gate.CryptoBridge.Walk.RawReach
import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink

import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Parts00To13
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Parts14To27
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Parts28To41
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Parts42To52
import Crypto.RawStoreTrace

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.SHA256.Compression CryptoBridge
attribute [local instance] bodyBindings

/-- Every instruction in the full compression trace agrees with its measured table row. -/
theorem registered : ∀ ins ∈ Decoded.instructions, RowLink ins := by
  simp only [Decoded.instructions, List.forall_mem_append]
  exact ⟨links00, links01, links02, links03, links04, links05, links06, links07,
    links08, links09, links10, links11, links12, links13, links14, links15,
    links16, links17, links18, links19, links20, links21, links22, links23,
    links24, links25, links26, links27, links28, links29, links30, links31,
    links32, links33, links34, links35, links36, links37, links38, links39,
    links40, links41, links42, links43, links44, links45, links46, links47,
    links48, links49, links50, links51, links52⟩

private theorem componentOfCover {ws : List Write} {addr : BitVec 64} {wr : Write} (written : wr ∈ ws)
    (covered : wr.component.Covers addr) :
    wr.component ∈ (ws.map Write.component).filter Component.isMem := by
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨wr, written, rfl⟩, ?_⟩
  generalize wr.component = c at covered ⊢
  cases c <;> first | exact covered.elim | rfl


/-- All registered writes in a SHA-256 compression call fit its local stack frame. -/
theorem storeTrace {start : RamState} {b hash block} (ready : ReadyToStep start)
    (loaded : ProgramLoaded start) (outside : ¬ InProgram b.rip) (pre : BlockPre start hash block) :
    _root_.Crypto.StoreTrace HkdfBody.table.ramWrites? b start Decoded.instructions.length
      ((Component.mem (stackPtr start) 288).Covers) := by
  intro j within
  let ins := Decoded.instructions[j]
  have atTick : Decoded.instructions[j]? = some ins := List.getElem?_eq_getElem within
  obtain ⟨pc, row, found, eq⟩ := registered ins (List.mem_of_getElem? atTick)
  apply (compressionPrefix ready loaded outside pre atTick).map
  intro r h
  obtain ⟨model, _, rip, _, access⟩ := h.access
  have ripAt : r.RIP = ins.address := rip.symm.trans (pc _ _ access)
  refine ⟨_, BodyTable.ramWrites_of_lookup (ripAt ▸ found), ?_⟩
  rintro a ⟨w, mem, covers⟩
  have mapped : w.component ∈ memoryComponents (row.ramEffect r) :=
    componentOfCover mem covers
  rw [(eq r default default).2] at mapped
  obtain ⟨raw, present, same⟩ := List.mem_map.mp (List.mem_filter.mp mapped).1
  exact h.bounded raw present a (same ▸ covers)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
