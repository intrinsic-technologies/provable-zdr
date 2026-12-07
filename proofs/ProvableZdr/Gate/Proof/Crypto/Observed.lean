import ProvableZdr.Gate.Proof.Composition

/-! Observations of PID 1 at the entry and first return of its linked SysV calls. -/
namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

def wordAt (s : KernelState) (a n : Nat) := bytesAt s a (littleBytes 8 n)
def reg (s : KernelState) (r : X86.Syntax.Reg) := (s.regValue r).toNat

def ParentUser (s : KernelState) : Prop := s.external.current = some pid1 ∧
  (s.external.task? pid1).any (fun t => t.phase.isUser) = true

/-- Interval up to the first return to this invocation's continuation. An arbitrary
interleaving or a shorter prefix that stops inside the callee supplies no result. -/
inductive UntilReturn (pc sp : Nat) : KernelState → KernelState → Prop
  | returned {s} : ParentUser s → s.RIP.toNat = pc → reg s .rsp = sp → UntilReturn pc sp s s
  | more {s d t es u} : ¬ (ParentUser s ∧ s.RIP.toNat = pc ∧ reg s .rsp = sp) →
      Engine.step P s d = .next t es → UntilReturn pc sp t u → UntilReturn pc sp s u

def CallReturned (entry : Nat) (s t : KernelState) : Prop :=
  (∃ h, Reached installed h s) ∧ ParentUser s ∧ s.RIP.toNat = entry ∧
  ∃ pc, wordAt s (reg s .rsp) pc ∧ pc < 2^64 ∧ UntilReturn pc (reg s .rsp + 8) s t

def slicesAt (s : KernelState) (ptrs lens : Nat) (bs : List ByteArray) : Prop :=
  ∀ i b, bs[i]? = some b → ∃ p, p < 2^64 ∧ wordAt s (ptrs + 8*i) p ∧
    wordAt s (lens + 8*i) b.size ∧ bytesAt s p b

def RustSlicesAt (s : KernelState) (base : Nat) (bs : List ByteArray) : Prop :=
  ∀ i b, bs[i]? = some b → ∃ p, p < 2^64 ∧ wordAt s (base + 16*i) p ∧
    wordAt s (base + 16*i+8) b.size ∧ bytesAt s p b

def success (s : KernelState) : Prop := (s.regValue .rax).setWidth 32 = 0

def GcmArgs (s : KernelState) (key iv aad input : ByteArray) : Prop :=
  key.size = 16 ∧ iv.size = 12 ∧ bytesAt s (reg s .rdi) key ∧ bytesAt s (reg s .rsi) iv ∧
  bytesAt s (reg s .rdx) aad ∧ reg s .rcx = aad.size ∧ bytesAt s (reg s .r8) input ∧
  reg s .r9 = input.size

end ProvableZdr.Gate.Proof
