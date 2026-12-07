import ProvableZdr.Gate.Proof.Pid1Prov.DecoderStack

/-! Dec::head preserves the outer decoder's result pointer in RBX and its cursor
in R14. Each row tracks one of these values for one caller of Dec::head. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 65536

namespace SavedPointer

def caller : SavedPointer → Nat
  | .textResult | .textCursor => 0x406073
  | .mapResult => 0x4062bd
  | .bytesResult | .bytesCursor => 0x406320

def callerSP : SavedPointer → Nat
  | .textResult | .textCursor => 0x447990
  | _ => 0x4479a0

def cursor : SavedPointer → Bool
  | .textCursor | .bytesCursor => true
  | _ => false

def reg (p : SavedPointer) : Reg := if p.cursor then .r14 else .rbx
def value (p : SavedPointer) : BitVec 64 := if p.cursor then 0x447a50 else 0x447b10

def move : SavedPointer → Nat
  | .textResult => 0x40606b
  | .textCursor => 0x406068
  | .mapResult => 0x4062b5
  | .bytesResult => 0x40631a
  | .bytesCursor => 0x406317

def push (p : SavedPointer) : Nat := if p.cursor then 0x405e72 else 0x405e74
def pop (p : SavedPointer) : Nat := if p.cursor then 0x405fea else 0x405fe9
def slot (p : SavedPointer) : Nat := p.callerSP - (if p.cursor then 24 else 32)

def beforePush (p : SavedPointer) : Row where
  anchors := [Span.at p.move]
  live := [⟨p.move + 3, p.caller, []⟩, ⟨0x405e70, p.push, [p.caller]⟩]
  regs := [p.reg]

def takeCalls := [0x405f35, 0x405f6f, 0x405fa8]
def takeStores := [0x406023, 0x406027, 0x406043, 0x406046]

def savedWord (p : SavedPointer) : Row where
  anchors := [Span.at p.push [p.caller]]
  live := [⟨if p.cursor then 0x405e74 else 0x405e75, p.pop, [p.caller]⟩,
    ⟨0x405fef, 0x405ffb, [p.caller]⟩] ++ takeCalls.map
      (fun t => ⟨0x406010, 0x40604a, [t,p.caller]⟩)
  bytes := [(p.slot, p.slot + 8)]
  byHand := match p with
    | .textResult => takeStores
    | .textCursor => 0x405e74 :: takeStores
    | _ => []

def afterPop (p : SavedPointer) : Row where
  anchors := [Span.at p.pop [p.caller]]
  live := ⟨if p.cursor then 0x405fec else 0x405fea, 0x405fee, [p.caller]⟩ ::
    match p with
    | .textResult | .textCursor => [⟨0x406078, 0x4060b2, []⟩, ⟨0x4060be, 0x406299, []⟩]
    | .mapResult => [⟨0x4062c2, 0x4062ef, []⟩, ⟨0x4062f7, 0x4062fd, []⟩]
    | .bytesResult | .bytesCursor => [⟨0x406325, 0x406351, []⟩, ⟨0x406360, 0x406390, []⟩]
  regs := [p.reg]

theorem beforeClosed (p : SavedPointer) : p.beforePush.closed = true := by cases p <;> decide +kernel
theorem savedClosed (p : SavedPointer) : p.savedWord.closed = true := by cases p <;> decide +kernel
theorem afterClosed (p : SavedPointer) : p.afterPop.closed = true := by cases p <;> decide +kernel

theorem savedQuiet (p : SavedPointer) : ∀ span ∈ p.savedWord.live,
    PhaseSrc.noSys span = true ∧ PhaseSrc.noCrypto span = true := by cases p <;> decide +kernel

end SavedPointer
end ProvableZdr.Gate.Proof.Pid1Prov.Decoder
