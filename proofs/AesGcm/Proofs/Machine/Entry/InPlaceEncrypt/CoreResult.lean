import AesGcm.Proofs.Machine.Entry.InPlaceEncrypt.Call
import AesGcm.Proofs.Machine.Runtime.Contracts

namespace AesGcm.Proofs.Machine.Entry.InPlaceEncrypt

open AesGcm.Spec AesGcm.Spec.Program Prelude X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs
open AesGcm.Proofs.Machine.Runtime

def corePostIn (code : CodeMap) (initial : RamState) (ret : BitVec 64) (bytes : ByteArray) (capacity : Nat)
    (ciphertext : ByteArray) (tag : Vector UInt8 16) (args : Values Value Reg.count) (mem : Ram) :=
  let fr := entryActivation initial ret
  Atom.All code args mem (LIR.Aes128gcmEncryptInPlace.frameAt .l101409 fr) ∧
  GPRsTyped args ∧ (args[5].get 64).toNat = capacity ∧
  RamWriteFrame fr.original mem [fr.region, span fr.r8 bytes.size] ∧
  mem[args[4].get 64 + 15]? = some 0 ∧
  (span fr.r8 bytes.size).HasBytes mem ciphertext ∧
  (span (args[4].get 64 + 16) 16).HasBytes mem ⟨tag.toArray⟩

abbrev corePost := corePostIn Extracted.programImage

/-- The original program-image instance reserves the whole output capacity. -/
theorem ValidCall.outputWritable {initial : RamState} {key nonce aad bytes capacity}
    (call : ValidCall initial key nonce aad bytes capacity) (pos : 0 < capacity) :
    Writable Extracted.programImage initial.external (initial.regValue .r8) capacity := by
  have buffer : ValidOutput (InPlace.outputRegion initial capacity) initial.external :=
    call.elim (fun h => h.outputInMemory.1) (fun h => h.2.outputInMemory)
  have separation := call.elim (fun h => h.separation) (fun h => h.2.separation)
  exact Writable.of_avoids buffer.2.1 buffer.2.2
    (separation.2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun x hx => Or.inl ⟨x.2, hx⟩) (fun _ h => Or.inr (not_pageTableEntriesApart_frames h))
    (Nat.le_refl _) (Nat.le_refl _) pos

end AesGcm.Proofs.Machine.Entry.InPlaceEncrypt
