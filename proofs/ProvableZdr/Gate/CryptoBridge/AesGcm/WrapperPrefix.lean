import ProvableZdr.Gate.CryptoBridge.AesGcm.CoreWrites
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRun

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.CFG.Refine
open _root_.AesGcm.Proofs.Machine _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program
open _root_.AesGcm.Proofs.Machine.Runtime
open Proof Prelude

/-- During key expansion and context initialization both wrappers use only the
2848-byte window below their entry RSP. -/
def prefixStack (entrySP a : Nat) : Prop := entrySP - 2848 ≤ a ∧ a < entrySP

private theorem entry_protect {m : FrameInfo} {fr : Activation} {r : RamState} {a : BitVec 64}
    (openOrSeal : m = Aes128gcmDecryptInPlace.frameInfo ∨ m = Aes128gcmEncryptInPlace.frameInfo)
    (framed : m.Pre Extracted.programImage fr r) (lab : Label)
    (outside : ¬ prefixStack fr.rsp.toNat a.toNat) :
    Atom.All (protect Extracted.programImage a) (lifted.locationOf lab r).arguments r.external (m.entryAtoms fr) := by
  apply protect_atoms (framed.entryAtoms lifted lab)
  intro base width member
  have only : base = fr.rsp - 2848 ∧ width = 2848 := by
    rcases openOrSeal with rfl | rfl <;>
      simpa [Aes128gcmDecryptInPlace.frameInfo, Aes128gcmEncryptInPlace.frameInfo,
        FrameInfo.entryAtoms, FrameInfo.entryFrame, FrameInfo.frameAtoms, FrameInfo.stackAtoms,
        FrameInfo.window, FrameInfo.entryRegs, FrameInfo.callSlotAtoms, Atom.gpr] using member
  obtain ⟨rfl, rfl⟩ := only
  have room : fr.low.toNat + 2848 ≤ fr.rsp.toNat := by
    rcases openOrSeal with rfl | rfl <;> exact framed.room
  intro i bound eq
  apply outside
  have idx : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have offset : (fr.rsp - 2848).toNat = fr.rsp.toNat - 2848 := stack_sub_toNat fr room (Nat.le_refl 2848)
  rw [eq]
  unfold prefixStack
  have limit := fr.rsp.isLt
  rw [BitVec.toNat_add_of_lt (by rw [offset, idx]; omega), offset, idx]
  omega

private theorem includes (a : BitVec 64) (x) (hx : x ∈ fnCode) :
    x ∈ protect Extracted.programImage a := List.mem_cons_of_mem _ (fnCode_sub_programImage x hx)

/-- All valid open inputs reach the length test while protecting any chosen byte
outside the stack, including the empty-input case. -/
theorem open_prefix {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.openOp.valid r x)
    (a : BitVec 64) (outside : ¬ prefixStack (stackPtr r).toNat a.toNat) :
    ∃ ret args mem, (program.sem (dialect (protect Extracted.programImage a))).Reaches
      ⟨lifted.locationOf .l101240 r, []⟩ ⟨⟨.l101280, args, mem⟩, []⟩ ∧
      Entry.InPlaceDecrypt.initializationPost false (protect Extracted.programImage a) x.key
        (Activation.ofEntry r aes128gcmDecryptInPlace.minStackBytes ret) args mem := by
  obtain ⟨ret, frame⟩ := Entry.InPlaceDecrypt.entryFrame valid
  let fr := Activation.ofEntry r aes128gcmDecryptInPlace.minStackBytes ret
  let loc := lifted.locationOf .l101240 r
  have inputs := valid.keyInMemory
  have read : Readable fr.original fr.rdi 16 := by
    simpa [fr, keyRegion, registerRegion, Activation.ofEntry, ByteArray.size] using
      Readable.of_hasBytes inputs.2.2 inputs.2.1
  have separate : (callStack fr).Disjoint (span fr.rdi 16) := by
    intro addr stk key
    apply valid.separation.1 (keyRegion r 16) (by simp) addr key
    simpa only [fr, callStack, Stack.region, Activation.ofEntry_low_toNat, Stack.returnAddressBytes,
      show fr.rsp = r.regValue .rsp from rfl] using stk
  obtain ⟨⟨_, args, mem⟩, pre, rfl, atoms, bp, types, writes, sched⟩ :=
    Entry.InPlaceDecrypt.keySchedule_reaches false _ (includes a) x.key fr loc.arguments
      (entry_protect (.inl rfl) frame .l101240 outside) (GPRsTyped.locationOf _ _ _) read inputs.2.2 separate
  obtain ⟨⟨_, args', mem'⟩, init, rfl, post⟩ :=
    Entry.InPlaceDecrypt.initialization_reaches false _ (includes a) x.key fr args mem atoms bp types sched writes
  exact ⟨ret, args', mem', pre.trans init, post⟩

/-- The selected seal entry reaches the call preparation with its key schedule
and context on the stack, preserving any marked byte outside that stack. -/
theorem seal_prefix {r : RamState} {x : Crypto.GcmInput} (valid : Crypto.sealOp.valid r x)
    (a : BitVec 64) (outside : ¬ prefixStack (stackPtr r).toNat a.toNat) :
    ∃ ret args mem, (program.sem (dialect (protect Extracted.programImage a))).Reaches
      ⟨lifted.locationOf .l101380 r, []⟩ ⟨⟨.l1013c8, args, mem⟩, []⟩ ∧
      Entry.InPlaceEncrypt.initializationPost (protect Extracted.programImage a) x.key
        (Entry.InPlaceEncrypt.entryActivation r ret) args mem := by
  obtain ⟨ret, frame, _⟩ := Entry.InPlaceEncrypt.reaches_core (Or.inl valid)
  let fr := Entry.InPlaceEncrypt.entryActivation r ret
  let loc := lifted.locationOf .l101380 r
  have inputs := valid.keyInMemory
  have read : Readable fr.original fr.rdi 16 := by
    simpa [fr, Entry.InPlaceEncrypt.entryActivation, keyRegion, registerRegion, Activation.ofEntry, ByteArray.size] using
      Readable.of_hasBytes inputs.2.2 inputs.2.1
  have separate : (callStack fr).Disjoint (span fr.rdi 16) := by
    intro addr stk key
    apply valid.separation.1 (keyRegion r 16) (by simp) addr key
    have stack : callStack fr = Stack.region r aes128gcmEncryptInPlace.minStackBytes := by
      simp only [fr, callStack, Stack.region, Activation.ofEntry_low_toNat, Stack.returnAddressBytes]; rfl
    rw [stack] at stk
    simp only [Stack.region, Stack.returnAddressBytes, MemoryRegion.Contains] at stk ⊢
    omega
  have cap : Readable fr.original (fr.rsp + 8) 8 := by
    change Readable r.external (r.regValue .rsp + BitVec.ofNat 64 8) 8
    rw [← ofNat_toNat_add]
    exact readable_of_word64At valid.capacityArgumentOnStack.2 valid.capacityArgumentOnStack.1
  obtain ⟨⟨_, args, mem⟩, pre, rfl, atoms, bp, types, writes, sched⟩ :=
    Entry.InPlaceEncrypt.keySchedule_reaches _ (includes a) x.key fr loc.arguments
      (entry_protect (.inr rfl) frame .l101380 outside) (GPRsTyped.locationOf _ _ _) read inputs.2.2 separate
  obtain ⟨⟨_, args', mem'⟩, init, rfl, post⟩ :=
    Entry.InPlaceEncrypt.initialization_reaches _ (includes a) x.key fr args mem atoms bp types sched writes cap
  exact ⟨ret, args', mem', pre.trans init, post⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
