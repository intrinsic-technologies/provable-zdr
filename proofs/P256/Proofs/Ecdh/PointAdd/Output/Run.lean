import P256.Proofs.Projective.Add.Output.Copy
import P256.Proofs.Projective.Add.Output.Setup
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Output
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
variable [Bindings] {s t u : RamState} {boundary : ReturnBoundary}

theorem execute_registers_timed [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {offset count : Nat} {bytes : List UInt8} {E : RamState → Effect}
    (state : FrameState s t 96 920 632)
    (block : _root_.Crypto.TracedBlock (fun _ => some []) boundary
      (fun t => t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 offset) bytes) E count)
    (bound : offset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom offset bytes.length = bytes)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset)
    (noMem : ∀ c ∈ (E t).components, ∀ a, ¬ c.Covers a)
    (sp : .reg 4 ∉ (E t).components)
    (hdf : Component.df ∉ (E t).components := by component_not_mem)
    (hmxcsr : Component.mxcsr ∉ (E t).components := by component_not_mem)
    (hfcw : Component.fcw ∉ (E t).components := by component_not_mem) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 96 920 632 ∧
      (E t).Holds t u ∧ u.external = t.external := by
  obtain ⟨u, run, ready, _, effect, _⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) offset bytes bound code) rip
  exact ⟨u, run, state.after_registers ready effect.agrees noMem sp,
    effect, effect.agrees.external noMem⟩

theorem execute_output_timed {entryOffset off srcOff value count : Nat} {endIP : BitVec 64}
    {source destination : RamState → BitVec 64} {bytes : List UInt8}
    (pre : CalleePre s boundary 0x1051f0 96 96 920) (state : FrameState s t 96 920 632)
    (block : _root_.Crypto.TracedBlock (fun _ => some []) boundary
      (Copy32.Pre (Extracted.textAddress + BitVec.ofNat 64 entryOffset) source destination)
      (codeRange (Extracted.textAddress + BitVec.ofNat 64 entryOffset) bytes)
      (Copy32.effect endIP source destination) count)
    (codeBound : entryOffset + bytes.length ≤ 118431)
    (code : Extracted.textBytes.toListFrom entryOffset bytes.length = bytes)
    (bound : off + 32 ≤ 96) (srcBound : srcOff + 32 ≤ 632)
    (src : source t = stackPtr t + BitVec.ofNat 64 srcOff)
    (dst : destination t = s.regValue .rdi + BitVec.ofNat 64 off)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 entryOffset)
    (input : MontgomeryAt t (source t) value) :
    ∃ u, Advances boundary count t u ∧ FrameState s u 96 920 632 ∧ u.RIP = endIP ∧
      MontgomeryAt u (destination t) value ∧ AgreesExcept (Copy32.components (destination t)) t u := by
  obtain ⟨u, run, ready, _, effect, _⟩ := block t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) entryOffset bytes codeBound code)
    (copy_output_pre pre state bound srcBound src dst rip)
  have agrees := Copy32.frame effect
  have writes : WritesWithin (Copy32.components (destination t))
      #v[registerRegion s .rdi 96, workRegion s 920] := by
    intro c hc a ha
    simp only [Copy32.components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    rw [dst] at ha
    exact ⟨registerRegion s .rdi 96, by simp, output_contains pre bound ha⟩
  have next := state.after_effect pre (by decide) ready agrees writes (by simp [Copy32.components])
  refine ⟨u, run, next, effect.rip, input.of_bytes_eq (Copy32.copy_bytes effect (Copy.source_readable (copy_output_pre pre state bound srcBound src dst rip)) ?_), agrees⟩
  rw [dst]
  exact ((output_writable pre (by decide) next.allocated).add off bound).toMemReadable

end P256.Proofs.Projective.Add.Output
