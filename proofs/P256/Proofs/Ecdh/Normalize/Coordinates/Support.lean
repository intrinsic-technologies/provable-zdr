import P256.Proofs.Ecdh.Normalize.Coordinates.Copy
import P256.Proofs.Projective.Add.Copy.Preservation

set_option autoImplicit false

namespace P256.Proofs.Ecdh.Normalize.Coordinates

open P256.Spec.Program P256.Spec.Program.Routines Program Program.ScalarFrame Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)

private theorem coordinate_input [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset sourceOffset value : Nat}
    {source destination : RamState → BitVec 64}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (state : FrameState s t 32 3464 2056)
    (sourceUpper : sourceOffset + 32 ≤ 1016)
    (src : source t = stackPtr t + BitVec.ofNat 64 sourceOffset)
    (dst : destination t = stackPtr t + 1016)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 entryOffset)
    (valueAt : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 (2056-sourceOffset)) value) :
    source t = stackPtr s-BitVec.ofNat 64 (2056-sourceOffset) ∧ destination t = stackPtr s-1040 ∧
    Copy32.Pre (Extracted.textAddress+BitVec.ofNat 64 entryOffset) source destination t := by
  have sourceAddr : source t = stackPtr s - BitVec.ofNat 64 (2056-sourceOffset) :=
    src.trans (scalar_stack_address (frameOffset := 2056) state.rsp (by decide) (by omega))
  have destAddr : destination t = stackPtr s - 1040 :=
    dst.trans (scalar_stack_address (frameOffset := 2056) state.rsp (by decide) (by decide))
  have input : Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t := by
    apply stack_pre pre state (offset := 1016) (by decide) dst rip
    · rw [src]
      exact stack_readable (frameOffset := 2056) pre state (by decide) (by omega)
    · rw [src,dst]
      exact RangeApart.offsets (stackPtr t) (a := 1016) (b := sourceOffset)
        (by decide) (by omega) (.inr sourceUpper)
  exact ⟨sourceAddr,destAddr,input⟩

theorem copy_coordinate_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset sourceOffset value : Nat} {endIP : BitVec 64}
    {source destination : RamState → BitVec 64} {bytes : List UInt8} {count : Nat} {decode : RamState → Option (List Write)}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (state : FrameState s t 32 3464 2056)
    (block : _root_.Crypto.TracedBlock decode boundary
      (Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (Copy32.effect endIP source destination) count)
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (sourceUpper : sourceOffset + 32 ≤ 1016)
    (src : source t = stackPtr t + BitVec.ofNat 64 sourceOffset)
    (dst : destination t = stackPtr t + 1016)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 entryOffset)
    (valueAt : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 (2056-sourceOffset)) value) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 32 3464 2056 ∧ u.RIP = endIP ∧
      MontgomeryAt u (stackPtr s - 1040) value ∧
      AgreesExcept (Copy32.components (stackPtr s - 1040)) t u := by
  obtain ⟨sourceAddr,destAddr,input⟩ := coordinate_input pre state sourceUpper src dst rip valueAt
  obtain ⟨u,run,st,ip,value,agrees⟩ := execute_stack_counted pre state block codeBound code
    (offset := 1016) (by decide) dst input (by rwa [sourceAddr])
  rw [destAddr] at value agrees
  exact ⟨u,run,st,ip,value,agrees⟩
theorem copy_preserves {s t u : RamState} {offset value : Nat}
    (agrees : AgreesExcept (Copy32.components (stackPtr s - 1040)) t u)
    (apart : OffsetsApart (-1040) 32 (-BitVec.ofNat 64 offset) 32)
    (input : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 offset) value) :
    MontgomeryAt u (stackPtr s - BitVec.ofNat 64 offset) value :=
  Projective.Add.Copy.stack_preserves agrees rfl apart input

end P256.Proofs.Ecdh.Normalize.Coordinates
