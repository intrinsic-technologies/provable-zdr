import ProvableZdr.Gate.Proof.Crypto.Deployment
import ProvableZdr.Gate.CryptoBridge.Body.P256
import ProvableZdr.Gate.CryptoBridge.Body.Hkdf
import ProvableZdr.Gate.CryptoBridge.BodyPush
import ProvableZdr.Gate.Proof.Crypto.BridgeEntry
import P256.Proofs.Program.Code
import P256.Proofs.Program.Stack
import Hkdf.Proofs.Common.Machine.Code

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate CryptoBridge X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge X86.Helpers

attribute [local instance] bodyBindings

private theorem saveGeometry (w : Wrapper) : ∀ (k : Fin w.saves.length) (b : Fin w.saves[k].2.bytes.length),
      let off := w.offset + w.saves[k].1 + b.val
      off < w.text.lengths.size ∧ w.text.base + off < 2^47 ∧
      Qemu.image.byte (w.text.fileOffset + off) = w.saves[k].2.bytes[b] := by
  cases w <;> decide +kernel

/-- The linked bytes of every register save, including the shorter SEC1 prologue, lie
in executable resident text at the release file offsets supplied by deployment. -/
theorem saveCodeAt (w : Wrapper) (j : Fin w.saves.length) {s : KernelState} {pc : BitVec 64}
    (text : ExecutableText (LinuxUserProofs.Memory.space s.external) s.external.backing w.text)
    (position : pc.toNat = w.text.base + (w.offset + w.saves[j].1)) :
    CodeIn (codeRange pc w.saves[j].2.bytes) s := by
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_codeRange_iff _ _ _).mp hx
  obtain ⟨within, low, value⟩ := saveGeometry w j b
  obtain ⟨m, _, mapping, _, execute, read⟩ := text _ within
  let addr := w.text.base + (w.offset + w.saves[j].1 + b.val)
  have exactAddr : (BitVec.add pc (BitVec.ofNat 64 b.val)).toNat = addr := by
    change (pc.toNat + b.val % 2^64) % 2^64 = _
    rw [position, Nat.mod_eq_of_lt (by omega : b.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    simp [addr, Nat.add_assoc]
  change (BitVec.add pc (BitVec.ofNat 64 b.val)).toNat < 2^47 ∧ CodeByte _ _ _
  exact ⟨exactAddr ▸ low, m, exactAddr ▸ mapping, execute, exactAddr ▸ read.trans value⟩

/-- Any input bits, timestamp and page-fault choice admit the register PUSH on the
deployed stack at this position in the save sequence. -/
theorem saveGuard (w : Wrapper) (j : Fin w.saves.length) (entrySP : Nat) {s : KernelState}
    (stack : WritableData (LinuxUserProofs.Memory.space s.external) s.external.backing
      (entrySP - w.stackBudget, w.stackBudget + 8))
    (room : w.stackBudget ≤ entrySP) (low : entrySP < 2^47)
    (position : (stackPtr s).toNat + 8 * j.val = entrySP) (i : StepInputs) :
    ForAllInputs (DataPushPre s.RIP) (attemptState s i.bits) := by
  have fits : ∀ k : Fin w.saves.length, 8 * k.val + 8 ≤ w.stackBudget := by cases w <;> decide
  have depth := fits j
  have addr : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    BitVec.toNat_sub_of_le (show (8 : BitVec 64) ≤ stackPtr s by change 8 ≤ (stackPtr s).toNat; omega)
  intro t pf
  letI := Platform.Profile.bindings t
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel t pf
  letI := dataModel t pf
  change DataStorePre s.RIP pushAddr 8 (attemptState s i.bits)
  refine ⟨rfl, (by change (pushAddr s).toNat + 8 ≤ 2^47; omega), ?_, trivial⟩
  intro offset small
  let a := (pushAddr s).toNat + offset
  have bounded : inRange (entrySP - w.stackBudget, w.stackBudget + 8) a := by
    change entrySP - w.stackBudget ≤ a ∧ a < entrySP - w.stackBudget + (w.stackBudget + 8)
    dsimp [a]
    omega
  obtain ⟨m, _, mapped, _, _, _, rwPerm⟩ := stack a bounded
  exact ⟨m, mapped, congrArg AddressSpace.Permissions.write rwPerm⟩

/-- The checked instruction table for each P-256 or HKDF wrapper. -/
noncomputable def keyBodyTable (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) : BodyTable w.text := by
  cases w with
  | secretKey | publicKey | sec1 | ecdh => exact P256Body.table
  | extract | expand => exact HkdfBody.table
  | openGcm | sealGcm => exact False.elim (key rfl)

attribute [local irreducible] P256Body.table HkdfBody.table

/-- A register save applies the same evaluated write list to the two backends.
The exact bare memory equality retains even a store that overwrites an equal byte. -/
theorem saveRowMemory {text} (row : LinkedRule text) (x : Save) (bytes : row.bytes = x.bytes)
    {r t : RamState} {s : KernelState} (i : StepInputs) (regs : r.GPR = s.GPR)
    (ready : ReadyToStep r) (code : CodeIn (codeRange row.pc row.bytes) r) (pre : DataPushPre row.pc r)
    (rs : X86.Machine.step r = some (.next t)) :
    t.external = (applyWrites r (row.writes s i)).external := by
  have ramExact : StepExact (σ := Ram) (DataPushPre row.pc) (codeRange row.pc x.bytes) (x.effect row.pc) := by
    cases x with
    | short op ok => exact push_r64_effect_exact_data row.pc op ok
    | rex rexByte op validPrefix ok => exact push_r64_rex_effect_exact_data row.pc rexByte op validPrefix ok
  have mem := ramExact r ready (bytes ▸ code) pre t rs
  have slot : pushAddr r = pushAddr (attemptState s i.bits) := congrArg (fun g => g[gprIndex 4] - (8 : BitVec 64)) regs
  have val : (Operand.reg x.source : Operand 64).read r = (Operand.reg x.source : Operand 64).read (attemptState s i.bits) :=
    congrArg (fun g => g[gprIndex x.source]) regs
  have same : x.effect row.pc r = x.effect row.pc (attemptState s i.bits) := by
    simp only [Save.effect, pushR64Effect, pushEffect, slot, val]
  simpa only [BodyRule.writes, row.stack.save x bytes, same] using mem

end ProvableZdr.Gate.Proof.Crypto
