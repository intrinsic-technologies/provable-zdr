import Crypto.TracedBlock
import P256.Proofs.PublicPoint.Normalize.Coordinates.Copy
import P256.Proofs.Projective.Add.Copy.Preservation

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize.Coordinates

open P256.Spec.Program P256.Spec.Program.Routines Program Program.ScalarFrame Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)

theorem copy_coordinate_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset sourceOffset value : Nat} {endIP : BitVec 64}
    {source destination : RamState → BitVec 64} {bytes : List UInt8}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : FrameState s t 65 3352 1944)
    {mark : RamState → RamState → Prop}
    (block : AdvanceTriple boundary
      (Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (fun r u => ((Copy32.effect endIP source destination) r).Holds r u ∧ mark r u))
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (sourceUpper : sourceOffset + 32 ≤ 264)
    (src : source t = stackPtr t + BitVec.ofNat 64 sourceOffset)
    (dst : destination t = stackPtr t + 264)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 entryOffset)
    (valueAt : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 (1944-sourceOffset)) value) :
    ∃ fuel u, Advances boundary fuel t u ∧ mark t u ∧ FrameState s u 65 3352 1944 ∧ u.RIP = endIP ∧
      MontgomeryAt u (stackPtr s - 1680) value ∧
      AgreesExcept (Copy32.components (stackPtr s - 1680)) t u := by
  have sourceAddr : source t = stackPtr s - BitVec.ofNat 64 (1944-sourceOffset) :=
    src.trans (scalar_stack_address (frameOffset := 1944) state.rsp (by decide) (by omega))
  have destAddr : destination t = stackPtr s - 1680 :=
    dst.trans (scalar_stack_address (frameOffset := 1944) state.rsp (by decide) (by decide))
  have input : Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t := by
    apply stack_pre pre state (offset := 264) (by decide) dst rip
    · rw [src]
      exact stack_readable (frameOffset := 1944) pre state (by decide) (by omega)
    · rw [src,dst]
      exact RangeApart.offsets (stackPtr t) (a := 264) (b := sourceOffset)
        (by decide) (by omega) (.inr sourceUpper)
  obtain ⟨fuel,u,run,witnessed,st,ip,value,agrees⟩ := execute_stack_tracked pre state block codeBound code
    (offset := 264) (by decide) dst input (by rwa [sourceAddr])
  rw [destAddr] at value agrees
  exact ⟨fuel,u,run,witnessed,st,ip,value,agrees⟩

theorem copy_coordinate_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset sourceOffset value : Nat} {endIP : BitVec 64}
    {source destination : RamState → BitVec 64} {bytes : List UInt8}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : FrameState s t 65 3352 1944)
    {count : Nat} {decode : RamState → Option (List Write)}
    (block : _root_.Crypto.TracedBlock decode boundary
      (Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (Copy32.effect endIP source destination) count)
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (sourceUpper : sourceOffset + 32 ≤ 264)
    (src : source t = stackPtr t + BitVec.ofNat 64 sourceOffset)
    (dst : destination t = stackPtr t + 264)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 entryOffset)
    (valueAt : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 (1944-sourceOffset)) value) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 65 3352 1944 ∧ u.RIP = endIP ∧
      MontgomeryAt u (stackPtr s - 1680) value ∧
      AgreesExcept (Copy32.components (stackPtr s - 1680)) t u := by
  obtain ⟨_,u,_,steps,result⟩ := copy_coordinate_tracked (mark := Advances boundary count)
    (bytes := bytes) (source := source) (destination := destination)
    (entryOffset := entryOffset) (endIP := endIP) pre state (by
      intro r ready loaded hp
      obtain ⟨u,steps,rd,code,held,_⟩ := block r ready loaded hp
      exact ⟨count,u,steps,rd,code,held,steps⟩) codeBound code sourceUpper src dst rip valueAt
  exact ⟨u,steps,result⟩

theorem copy_preserves {s t u : RamState} {offset value : Nat}
    (agrees : AgreesExcept (Copy32.components (stackPtr s - 1680)) t u)
    (apart : OffsetsApart (-1680) 32 (-BitVec.ofNat 64 offset) 32)
    (input : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 offset) value) :
    MontgomeryAt u (stackPtr s - BitVec.ofNat 64 offset) value :=
  Projective.Add.Copy.stack_preserves agrees rfl apart input

end P256.Proofs.PublicPoint.Normalize.Coordinates
