import P256.Proofs.Projective.Add.Copy.Stack
import P256.Proofs.Program.ScalarFrame.Copy32Bytes
import P256.Proofs.Program.ScalarFrame.Memory
import P256.Proofs.Projective.Preserve
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.Memory.Readable
set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)

namespace P256.Proofs.PublicPoint.Normalize.Coordinates

open P256.Proofs.Program.ScalarFrame.Copy32
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem stack_pre [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {source destination : RamState → BitVec 64} {offset : Nat}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : FrameState s t 65 3352 1944)
    (bound : offset + 32 ≤ 1944) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (rip : t.RIP = entry) (readable : MemReadable t (source t) 32)
    (apart : RangeApart (destination t) 32 (source t) 32) : Pre entry source destination t := by
  refine ⟨rip, ?_, ?_, apart, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals exact P256.Proofs.Common.Memory.memReadable_sub readable _ 8 (by decide)
  · intro i hi
    rw [dst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals
      first
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 1944) pre state (by decide) (offset := offset + 0) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 1944) pre state (by decide) (offset := offset + 8) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 1944) pre state (by decide) (offset := offset + 16) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 1944) pre state (by decide) (offset := offset + 24) (len := 8) (by omega) (by decide)
  · intro i hi off len hc
    rw [dst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals
      first
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 1944) pre state (by decide) (offset := offset + 0) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 1944) pre state (by decide) (offset := offset + 8) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 1944) pre state (by decide) (offset := offset + 16) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 1944) pre state (by decide) (offset := offset + 24) (len := 8) (by omega) hc

theorem execute_stack_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset offset x : Nat} {endIP : BitVec 64} {source destination : RamState → BitVec 64}
    {bytes : List UInt8}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352) (state : FrameState s t 65 3352 1944)
    {mark : RamState → RamState → Prop}
    (block : AdvanceTriple boundary (Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (fun r u => ((effect endIP source destination) r).Holds r u ∧ mark r u))
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (bound : offset + 32 ≤ 1896) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (input : Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t)
    (hx : MontgomeryAt t (source t) x) :
    ∃ fuel u, Advances boundary fuel t u ∧ mark t u ∧ FrameState s u 65 3352 1944 ∧ u.RIP = endIP ∧
      MontgomeryAt u (destination t) x ∧ AgreesExcept (components (destination t)) t u := by
  obtain ⟨fuel, u, run, ready, _, result, witnessed⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) entryOffset bytes codeBound code) input
  have agrees := frame result
  have dst' : destination t = stackPtr s - BitVec.ofNat 64 (1944-offset) :=
    dst.trans (scalar_stack_address (frameOffset := 1944) state.rsp (by decide) (by omega))
  have writes : WritesWithin (components (destination t))
      #v[registerRegion s .rdi 65, workRegion s 3352] := by
    intro c hc a ha
    simp only [components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    rw [dst'] at ha
    exact ⟨workRegion s 3352, by simp, work_contains pre (by omega) (by omega) ha⟩
  have next := state.after_effect pre (by decide) ready agrees writes (by simp [components])
  refine ⟨fuel, u, run, witnessed, next, result.rip, hx.of_bytes_eq (copy_bytes result (Projective.Add.Copy.source_readable input) ?_), agrees⟩
  have readable := stack_readable (frameOffset := 1944) pre next (by decide) (offset := offset) (len := 32) (by omega)
  have sp : stackPtr u = stackPtr t := agrees.read (n := 64) (r := 4) (by simp [components])
  rw [sp, ← dst] at readable
  exact readable

end P256.Proofs.PublicPoint.Normalize.Coordinates
