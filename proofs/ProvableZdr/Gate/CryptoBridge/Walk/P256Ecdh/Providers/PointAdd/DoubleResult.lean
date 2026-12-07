import P256.Proofs.Field.Double.Entry

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs P256.Proofs.Program

/-- Reattach a returned addition to the two-instruction doubling entry. The
tail jump reuses the original stack word and produces its result in the same buffer. -/
theorem doubleResult [Bindings] {s d u : RamState} {b : ReturnBoundary} {n : Nat}
    (start : Advances b 2 s d) (held : AgreesExcept [.reg 2, .rip] s d)
    (body : Advances b n d u) (result : CalleeResult d u b 32 16) :
    Advances b (2+n) s u ∧ CalleeResult s u b 32 16 ∧
    (returnBoundary d).rip = (returnBoundary s).rip := by
  have memory := held.external (by simp [Component.Covers])
  have rsp : d.regValue .rsp = s.regValue .rsp := held.read (n := 64) (r := 4) (by simp)
  have output : d.regValue .rdi = s.regValue .rdi := held.read (n := 64) (r := 7) (by simp)
  have saved : CalleeSavedRegistersUnchanged s d := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact held.read (n := 64) (r := 3) (by simp)
    · exact held.read (n := 64) (r := 5) (by simp)
    · exact held.read (n := 64) (r := 12) (by simp)
    · exact held.read (n := 64) (r := 13) (by simp)
    · exact held.read (n := 64) (r := 14) (by simp)
    · exact held.read (n := 64) (r := 15) (by simp)
  refine ⟨start.trans body, result.prepend_registers start memory rsp output saved
    (held.mxcsr (by simp)) (held.fcw (by simp)), ?_⟩
  change memLoad d.external (stackPtr d) 64 = memLoad s.external (stackPtr s) 64
  rw [memory, show stackPtr d = stackPtr s from rsp]

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
