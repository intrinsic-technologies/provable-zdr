import ProvableZdr.Gate.CryptoBridge.AesGcm.WrapperPrefix
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedInstruction

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.CFG.Refine
open _root_.AesGcm.Proofs.Machine _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program
open _root_.AesGcm.Proofs.Machine.Runtime
open Proof Prelude

private theorem output_protect {r : RamState} {n cap : Nat} {addr : BitVec 64}
    (raw : Writable Extracted.programImage r.external (r.regValue .r8) n) (space : n ≤ cap)
    (outside : ¬ inRange ((r.regValue .r8).toNat, cap) addr.toNat) :
    Writable (protect Extracted.programImage addr) r.external (r.regValue .r8) n := by
  apply writable_protect raw
  intro i hi eq
  apply outside
  have low := raw.readable.low
  have idx : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [eq, BitVec.toNat_add_of_lt (by rw [idx]; omega), idx]
  change (r.regValue .r8).toNat ≤ _ ∧ _ < (r.regValue .r8).toNat + cap
  omega

private theorem protected_open {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.openOp.valid r x)
    (addr : BitVec 64) (stack : ¬ prefixStack (stackPtr r).toNat addr.toNat)
    (data : ¬ inRange ((r.regValue .r8).toNat, x.data.size) addr.toNat) :
    ∃ out, program.Exec (dialect (protect Extracted.programImage addr)) ⟨lifted.locationOf .l101240 r, []⟩ out := by
  obtain ⟨ret, args, mem, reach, init⟩ := open_prefix valid addr stack
  let code := protect Extracted.programImage addr
  have inc (p) (h : p ∈ fnCode) : p ∈ code := List.mem_cons_of_mem _ (fnCode_sub_programImage p h)
  by_cases large : 16 ≤ x.data.size
  · have inputs := Entry.InPlaceDecrypt.buffer_inputs_of_validCall (ret := ret) valid (RamWriteFrame.refl _ _)
    obtain ⟨out, run, _⟩ := Entry.InPlaceDecrypt.core_execIn code inc valid args mem
      (fun pos => output_protect (inputs.2.2.2.2.2.2.1 pos) (Nat.sub_le _ _) data) init large
      (Core.decrypt_call false code inc _ _ _ _ _ _ _)
    exact ⟨out, Program.Exec.of_sem (reach.exec run.sem)⟩
  · have below : (r.regValue .r9).toNat < 16 := by rw [valid.lengthArgumentMatchesBuffer]; omega
    obtain ⟨out, run, _⟩ := Entry.InPlaceDecrypt.reject_exec false code
      (Activation.ofEntry r aes128gcmDecryptInPlace.minStackBytes ret) args mem init.2.2.2.2 init.1 below
    exact ⟨out, Program.Exec.of_sem (reach.exec run.sem)⟩

private theorem protected_seal {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.sealOp.valid r x)
    (addr : BitVec 64) (stack : ¬ prefixStack (stackPtr r).toNat addr.toNat)
    (data : ¬ inRange ((r.regValue .r8).toNat, x.data.size + 16) addr.toNat) :
    ∃ out, program.Exec (dialect (protect Extracted.programImage addr)) ⟨lifted.locationOf .l101380 r, []⟩ out := by
  obtain ⟨_, args, mem, reach, init⟩ := seal_prefix valid addr stack
  let code := protect Extracted.programImage addr
  have inc (p) (h : p ∈ fnCode) : p ∈ code := List.mem_cons_of_mem _ (fnCode_sub_programImage p h)
  have call : Entry.InPlaceEncrypt.ValidCall r x.key x.nonce x.aad x.data (x.data.size + 16) := .inl valid
  have output (pos) := output_protect (call.outputWritable pos) (Nat.le_refl _) data
  obtain ⟨args', mem', _, _, core, _, post⟩ := Entry.InPlaceEncrypt.core_reachesIn code inc call args mem output init
  obtain ⟨out, finish, _⟩ := Entry.InPlaceEncrypt.exec_of_corePostIn code inc call args' mem' output post
  exact ⟨out, Program.Exec.of_sem ((reach.trans core).exec finish.sem)⟩

/-- The measured caller stack contains the invocation's entry-bounded stack. -/
theorem entryFootprint_subset {im e ret} (call : CryptoCall im e ret) (w : Wrapper) {out a}
    (inside : w.writeFootprint out (reg e.after .rsp) (reg e.after .rsp) a) :
    w.writeFootprint out (reg e.after .rsp) (reg e.before .rsp) a := by
  rcases inside with output | stack | arena
  · exact Or.inl output
  · have top : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
    exact Or.inr (Or.inl ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (by omega)⟩)
  · exact Or.inr (Or.inr arena)

/-- Every evaluated store in every reached lifted block of either matched
wrapper lies within its actual invocation footprint. The bound includes
stores of equal bytes, every nested call and the complete seal tag. -/
theorem wrapper_entry_writes (w : Wrapper) {e : Spec.Gate.Edge} {r : RamState} (view : Crypto.EntryView e.after r)
    (x : (Crypto.operation w).1) (image : (Crypto.operation w).2.image = .aesGcm)
    (valid : (Crypto.operation w).2.valid r x)
    (entry : e.after.RIP.toNat = (Crypto.operation w).2.entry) {s : lifted.State} (path :
      (program.sem (dialect Extracted.programImage)).Reaches
        ⟨lifted.locationOf (entryLabel w) r, []⟩ s)
    {a : BitVec 64} (store : blockWrites Extracted.programImage a
      (program.blocks s.location.label) s.location.arguments s.location.store) :
    w.writeFootprint (CryptoImage.aesGcm.output e.after) (e.after.regValue .rsp).toNat
      (e.after.regValue .rsp).toNat a.toNat := by
  apply writes_inside_of_protected_runs (prefixRun := path) (store := store)
  intro addr outside
  have sp : stackPtr r = e.after.regValue .rsp := view.registers .rsp
  have bp := view.registers .r8
  have len := view.registers .r9
  cases w <;> try contradiction
  · apply protected_open valid addr
    · rintro ⟨lo, hi⟩
      apply outside; right; left
      change (e.after.regValue .rsp).toNat - 2976 ≤ _ ∧ _ < (e.after.regValue .rsp).toNat
      rw [sp] at lo hi
      omega
    · intro hit
      apply outside; left
      have pc : e.after.RIP.toNat ≠ 0x30001380 := entry ▸ (by decide : Crypto.openOp.entry ≠ 0x30001380)
      simpa only [CryptoImage.output, pc, ↓reduceIte, Nat.add_zero, ← bp, ← len, valid.lengthArgumentMatchesBuffer] using hit
  · apply protected_seal valid addr
    · rintro ⟨lo, hi⟩
      apply outside; right; left
      change (e.after.regValue .rsp).toNat - 2976 ≤ _ ∧ _ < (e.after.regValue .rsp).toNat
      rw [sp] at lo hi
      omega
    · intro hit
      apply outside; left
      have pc : e.after.RIP.toNat = 0x30001380 := entry
      simpa only [CryptoImage.output, pc, ↓reduceIte, ← bp, ← len, valid.lengthArgumentMatchesBuffer] using hit

end ProvableZdr.Gate.CryptoBridge.AesGcm
