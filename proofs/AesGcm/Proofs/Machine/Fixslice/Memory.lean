import AesGcm.Proofs.Machine.Fixslice.Conversion
import X86Proofs.Program.ReadWrite.Store

namespace AesGcm.Proofs.Machine.Fixslice

open X86 X86.Machine X86Proofs _root_.X86Proofs

def memoryBlock (m : Ram) (a : BitVec 64) : Fin 16 → BitVec 8 :=
  fun j ↦ (memByte m (a + BitVec.ofNat 64 j.val)).toBitVec

def memoryBlocks (m : Ram) (a : BitVec 64) : Blocks :=
  fun b ↦ memoryBlock m (a + BitVec.ofNat 64 (16 * b.val))

end AesGcm.Proofs.Machine.Fixslice
