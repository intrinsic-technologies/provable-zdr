import Crypto.TracedBlock
import P256.Proofs.Projective.Add.Copy.Stack
import P256.Proofs.Program.ScalarFrame.Copy32Bytes
import P256.Proofs.Program.ScalarFrame.Memory
import P256.Proofs.Projective.Preserve
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.Memory.Readable
set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)

namespace P256.Proofs.Ecdh.Normalize.Coordinates

open P256.Proofs.Program.ScalarFrame.Copy32
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem stack_pre [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {source destination : RamState → BitVec 64} {offset : Nat}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (state : FrameState s t 32 3464 2056)
    (bound : offset + 32 ≤ 2056) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (rip : t.RIP = entry) (readable : MemReadable t (source t) 32)
    (apart : RangeApart (destination t) 32 (source t) 32) : Copy32.Pre entry source destination t := by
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
          stack_writable (frameOffset := 2056) pre state (by decide) (offset := offset + 0) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 2056) pre state (by decide) (offset := offset + 8) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 2056) pre state (by decide) (offset := offset + 16) (len := 8) (by omega) (by decide)
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_writable (frameOffset := 2056) pre state (by decide) (offset := offset + 24) (len := 8) (by omega) (by decide)
  · intro i hi off len hc
    rw [dst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals
      first
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 2056) pre state (by decide) (offset := offset + 0) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 2056) pre state (by decide) (offset := offset + 8) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 2056) pre state (by decide) (offset := offset + 16) (len := 8) (by omega) hc
      | simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
          stack_code (frameOffset := 2056) pre state (by decide) (offset := offset + 24) (len := 8) (by omega) hc

theorem stack_effect [Bindings] {s t u : RamState} {boundary : ReturnBoundary}
    {entryOffset offset x : Nat} {endIP : BitVec 64} {source destination : RamState → BitVec 64}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (state : FrameState s t 32 3464 2056)
    (bound : offset + 32 ≤ 2008) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (input : Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t)
    (hx : MontgomeryAt t (source t) x)
    (ready : ReadyToStep u) (result : (effect endIP source destination t).Holds t u) :
    FrameState s u 32 3464 2056 ∧ u.RIP = endIP ∧
      MontgomeryAt u (destination t) x ∧ AgreesExcept (components (destination t)) t u := by
  have agrees := frame result
  have dst' : destination t = stackPtr s - BitVec.ofNat 64 (2056-offset) :=
    dst.trans (scalar_stack_address (frameOffset := 2056) state.rsp (by decide) (by omega))
  have writes : WritesWithin (components (destination t))
      #v[registerRegion s .rdi 32, workRegion s 3464] := by
    intro c hc a ha
    simp only [components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    rw [dst'] at ha
    exact ⟨workRegion s 3464, by simp, work_contains pre (by omega) (by omega) ha⟩
  have next := state.after_effect pre (by decide) ready agrees writes (by simp [components])
  refine ⟨next, result.rip, hx.of_bytes_eq (copy_bytes result (Projective.Add.Copy.source_readable input) ?_), agrees⟩
  have readable := stack_readable (frameOffset := 2056) pre next (by decide) (offset := offset) (len := 32) (by omega)
  have sp : stackPtr u = stackPtr t := agrees.read (n := 64) (r := 4) (by simp [components])
  rw [sp, ← dst] at readable
  exact readable

theorem execute_stack_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset offset x : Nat} {endIP : BitVec 64} {source destination : RamState → BitVec 64}
    {bytes : List UInt8} {count : Nat} {decode : RamState → Option (List Write)}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (state : FrameState s t 32 3464 2056)
    (block : _root_.Crypto.TracedBlock decode boundary (Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (effect endIP source destination) count)
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (bound : offset + 32 ≤ 2008) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (input : Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t)
    (hx : MontgomeryAt t (source t) x) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 32 3464 2056 ∧ u.RIP = endIP ∧
      MontgomeryAt u (destination t) x ∧ AgreesExcept (components (destination t)) t u := by
  obtain ⟨u,run,ready,_,result,_⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) entryOffset bytes codeBound code) input
  exact ⟨u,run,stack_effect pre state bound dst input hx ready result⟩
end P256.Proofs.Ecdh.Normalize.Coordinates
