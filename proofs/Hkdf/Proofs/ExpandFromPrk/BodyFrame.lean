import Hkdf.Proofs.ExpandFromPrk.Dispatch
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.NewExpand.Calls

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.NewExpand (ExpandResult writtenLength)
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Caller state across the call at 0x200013fc to the common expansion body. -/
structure BodyEntry [Bindings] (initial s : RamState) : Prop where
  run : Running initial s
  saved : SavedRegisters initial s
  rsp : stackPtr s = stackPtr initial - 384
  output : s.regValue .rcx = initial.regValue .r8
  boundary : returnBoundary s = ⟨0x20001401, stackPtr initial - 376⟩

private theorem stackContains {s : RamState} {a : Nat} (reserve : Nat) :
    (Stack.region s reserve).Contains a ↔
      (stackPtr s).toNat - reserve ≤ a ∧ a < (stackPtr s).toNat + 8 := by
  unfold MemoryRegion.Contains
  rw [stack_region_end]
  rfl

theorem SavedRegisters.of_frame {initial s t : RamState} {n : Nat}
    {regions : Vector MemoryRegion n} (saved : SavedRegisters initial s)
    (stack : Stack.Valid initial hkdfSha256ExpandMinStackBytes)
    (frame : MemoryWriteFrame s t regions)
    (apart : ∀ a, (stackPtr initial).toNat - 48 ≤ a → a < (stackPtr initial).toNat + 8 →
      ∀ r ∈ regions, ¬ r.Contains a) : SavedRegisters initial t := by
  have low : 2648 ≤ (stackPtr initial).toNat := (stack_bounds stack).1
  have high := (stack_bounds stack).2
  have start : (stackPtr initial - 48).toNat = (stackPtr initial).toNat - 48 :=
    stack_sub_toNat stack (show 48 ≤ 2648 by decide)
  have same : (Component.mem (stackPtr initial - 48) 56).Agrees s t := by
    apply frame_agrees_of_disjoint frame
    · rw [start]
      omega
    · intro region member address contains
      change (stackPtr initial - 48).toNat ≤ address ∧
        address < (stackPtr initial - 48).toNat + 56 at contains
      rw [start] at contains
      exact apart address contains.1 (by omega) region member
  let offsets : List Nat := [48,40,32,24,16,8,0]
  have bound (offset : Nat) (member : offset ∈ offsets) : offset ≤ 48 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  have slots := agrees_memLoad_slots same offsets (48 - ·)
    (fun offset member ↦ by have := bound offset member; omega)
  have slot (offset : Nat) (member : offset ∈ offsets) :
      memLoad t.external (stackPtr initial - BitVec.ofNat 64 offset) 64 =
        memLoad s.external (stackPtr initial - BitVec.ofNat 64 offset) 64 := by
    have split : (48 : BitVec 64) =
        BitVec.ofNat 64 offset + BitVec.ofNat 64 (48 - offset) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (bound offset member)]
      rfl
    have word := slots offset member
    rw [split, ← BitVec.sub_sub, BitVec.sub_add_cancel] at word
    exact word
  exact ⟨(slot 8 (by decide)).trans saved.rbp, (slot 16 (by decide)).trans saved.r15,
    (slot 24 (by decide)).trans saved.r14, (slot 32 (by decide)).trans saved.r13,
    (slot 40 (by decide)).trans saved.r12, (slot 48 (by decide)).trans saved.rbx,
    by rw [← saved.ret]; simpa using slot 0 (by decide)⟩

private theorem innerStack {initial s : RamState} {a : Nat}
    (stack : Stack.Valid initial hkdfSha256ExpandMinStackBytes)
    (rsp : stackPtr s = stackPtr initial - 384) :
    (Stack.region s 2264).Contains a ↔
      (stackPtr initial).toNat - 2648 ≤ a ∧ a < (stackPtr initial).toNat - 376 := by
  have low : 2648 ≤ (stackPtr initial).toNat := stack.2.2.1
  rw [stackContains, rsp, show (stackPtr initial - 384).toNat = (stackPtr initial).toNat - 384 from
    stack_sub_toNat stack (show 384 ≤ 2648 by decide)]
  omega

theorem bodyFrame [Bindings] {initial s t : RamState} {key : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial key info length) (enough : 32 ≤ key.size) (entry : BodyEntry initial s)
    (result : ExpandResult s t (returnBoundary initial) key (concatenation info) length) :
    SavedRegisters initial t ∧ MemoryWriteFrame initial t
      #v[expandOutputRegion initial (writtenLength length), Stack.region initial hkdfSha256ExpandMinStackBytes] := by
  have low : 2648 ≤ (stackPtr initial).toNat := call.stack.2.2.1
  have output (k : Nat) : registerRegion s .rcx k = expandOutputRegion initial k := by
    change (⟨(s.regValue .rcx).toNat, k⟩ : MemoryRegion) = ⟨(initial.regValue .r8).toNat, k⟩
    rw [entry.output]
  have subStack (a : Nat) (h : (Stack.region s 2264).Contains a) :
      (stackPtr initial).toNat - 2648 ≤ a ∧ a < (stackPtr initial).toNat - 376 :=
    (innerStack call.stack entry.rsp).mp h
  constructor
  · apply SavedRegisters.of_frame entry.saved call.stack result.frame
    intro a hlo hhi r hr ha
    rcases (show r = registerRegion s .rcx (writtenLength length) ∨ r = Stack.region s 2264 by
      simpa using hr) with rfl | rfl
    · rw [output] at ha
      have contains : (Stack.region initial hkdfSha256ExpandMinStackBytes).Contains a :=
        (stackContains 2648).mpr ⟨by omega, hhi⟩
      by_cases h : length ≤ 8160
      · simp only [writtenLength, h, ↓reduceIte] at ha
        have pos : 0 < length := by
          change _ ≤ a ∧ a < _ + length at ha
          omega
        exact (call.separationIfWritten enough pos h).1 ⟨0, by decide⟩ ⟨1, by decide⟩
          (by decide) _ ha contains
      · simp only [writtenLength, h, ↓reduceIte, expandOutputRegion, registerRegion, MemoryRegion.Contains,
          Nat.add_zero] at ha
        omega
    · have := subStack a ha
      omega
  · apply memoryWriteFrame_trans (frame_mono entry.run.frame ?_) (frame_mono result.frame ?_)
    · intro r hr a ha
      have eq := Vector.mem_singleton.mp hr
      subst r
      exact ⟨_, by simp, ha⟩
    · intro r hr a ha
      rcases (show r = registerRegion s .rcx (writtenLength length) ∨ r = Stack.region s 2264 by
        simpa using hr) with rfl | rfl
      · rw [output] at ha
        exact ⟨_, by simp, ha⟩
      · have h := subStack a ha
        exact ⟨Stack.region initial hkdfSha256ExpandMinStackBytes, by simp,
          (stackContains 2648).mpr ⟨h.1, by omega⟩⟩

end Hkdf.Proofs.ExpandFromPrk
