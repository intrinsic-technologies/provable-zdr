import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax Census.Prov Sub.Kept

/-- The five header widths use one cursor load and one buffer load each. -/
inductive HeaderArm where
  | small | byte | word | dword | qword
  deriving DecidableEq

namespace HeaderArm

def cursorLoad : HeaderArm → Nat
  | .small => 0x40641a | .byte => 0x406430 | .word => 0x406461
  | .dword => 0x4064ab | .qword => 0x4064d9

def baseLoad : HeaderArm → Nat
  | .small => 0x406491 | .byte => 0x40644a | .word => 0x40647f
  | .dword => 0x4064c7 | .qword => 0x4064ed

def indexReg : HeaderArm → Reg
  | .small | .qword => .rcx | _ => .r8

def baseReg : HeaderArm → Reg
  | .qword => .r8 | _ => .rax

def cursorRow (arm : HeaderArm) : Row where
  anchors := [Span.at arm.cursorLoad]
  live := match arm with
    | .small => [⟨0x40641e,0x406422,[]⟩, ⟨0x40648e,0x406491,[]⟩]
    | _ => [⟨arm.cursorLoad + 4,arm.baseLoad,[]⟩]
  regs := [arm.indexReg]

def firstStore (arm : HeaderArm) := arm.baseLoad + 3

def afterReg : HeaderArm → Reg
  | .qword => .rax | p => p.indexReg

def nextSource : HeaderArm → Nat
  | .qword => 0x40650f | p => p.firstStore

def payloadRow (arm : HeaderArm) : Row where
  anchors := [Span.at arm.baseLoad]
  live := match arm with
    | .qword => [⟨0x4064f0,0x40650a,[]⟩, Span.at 0x40650f]
    | _ => [Span.at arm.firstStore]
  regs := [arm.baseReg, arm.afterReg]

def advanced : Row where
  anchors := [Span.at 0x4064e5]
  live := [⟨0x4064e9,0x4064ed,[]⟩]
  regs := [.rax]

def descriptor : Row where
  anchors := [Span.at 0x4063c6, Span.at 0x406536]
  live := [⟨0x406410,0x40644a,[]⟩, ⟨0x406458,0x40647f,[]⟩, ⟨0x40648e,0x406491,[]⟩,
    ⟨0x4064a2,0x4064c7,[]⟩, ⟨0x4064d5,0x4064ed,[]⟩]
  regs := [.rdi]
  bytes := [(0x447a50,0x447a68)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem closed (arm : HeaderArm) : arm.cursorRow.closed = true ∧ arm.payloadRow.closed = true := by
  cases arm <;> constructor <;> decide +kernel

set_option maxRecDepth 65536 in
theorem advancedClosed : advanced.closed = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem descriptorClosed : descriptor.closed = true ∧
    descriptor.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true := by
  constructor
  · refine Row.closed_of_live rfl (by decide +kernel) ?_
    conv => lhs; arg 1; simp only [descriptor]
    kept_spans
  · decide +kernel

end HeaderArm
end ProvableZdr.Gate.Proof.Pid1Prov
