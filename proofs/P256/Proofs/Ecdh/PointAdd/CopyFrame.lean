import P256.Proofs.Projective.Add.Copy.Stack
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Copy
open P256.Proofs.Program.ScalarFrame.Copy32
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem execute_stack_timed [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entryOffset offset x : Nat} {endIP : BitVec 64} {source destination : RamState → BitVec 64}
    {bytes : List UInt8}
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (block : _root_.Crypto.TracedBlock (fun _ => some []) boundary (Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (effect endIP source destination) 8)
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (bound : offset + 32 ≤ 584) (dst : destination t = stackPtr t + BitVec.ofNat 64 offset)
    (input : Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination t)
    (hx : MontgomeryAt t (source t) x) :
    ∃ u, Advances boundary 8 t u ∧ FrameState s u 96 920 632 ∧ u.RIP = endIP ∧
      MontgomeryAt u (destination t) x ∧ AgreesExcept (components (destination t)) t u := by
  obtain ⟨u, run, ready, _, result, _⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) entryOffset bytes codeBound code) input
  have agrees := frame result
  have dst' : destination t = stackPtr s - BitVec.ofNat 64 (632-offset) :=
    dst.trans (scalar_stack_address (frameOffset := 632) state.rsp (by decide) (by omega))
  have writes : WritesWithin (components (destination t))
      #v[registerRegion s .rdi 96, workRegion s 920] := by
    intro c hc a ha
    simp only [components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    rw [dst'] at ha
    exact ⟨workRegion s 920, by simp, work_contains pre (by omega) (by omega) ha⟩
  have next := state.after_effect pre (by decide) ready agrees writes (by simp [components])
  refine ⟨u, run, next, result.rip, hx.of_bytes_eq (copy_bytes result (source_readable input) ?_), agrees⟩
  have readable := stack_readable (frameOffset := 632) pre next (by decide) (offset := offset) (len := 32) (by omega)
  have sp : stackPtr u = stackPtr t := agrees.read (n := 64) (r := 4) (by simp [components])
  rw [sp, ← dst] at readable
  exact readable

end P256.Proofs.Projective.Add.Copy
