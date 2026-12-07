import Hkdf.Proofs.Standard.Update.Correctness
import Hkdf.Proofs.Standard.Traced.Update.Steps

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Update

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine

/-- Pairing obligations for every segment of the Standard input loop. Each
straight-line segment is given by its entry invariant and its exact run; each
call is given by its callee precondition and returns the callee result. -/
structure UpdateHooks [Bindings] (initial : RamState) (salt : Option ByteArray) (inputs : Array Input)
    (selected : RamState → Prop) : Prop where
  dispatch : ∀ {a u}, selected a → Initialized initial a salt → Advances (returnBoundary initial) 2 a u →
    u.RIP = (if memLoad a.external (stackPtr a + 8) 64 = 0 then 0x20001724 else 0x2000160d) → selected u
  enter : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x2000160d → Advances (returnBoundary initial) 3 a u →
    selected u
  load : ∀ {a u index}, selected a → LoopState initial a salt inputs index →
    MemReadable a (initial.regValue .rdi + BitVec.ofNat 64 (8 * index)) 8 →
    MemReadable a (initial.regValue .rdx + BitVec.ofNat 64 (8 * index)) 8 →
    Advances (returnBoundary initial) 5 a u → selected u
  prepare : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x20001664 → Advances (returnBoundary initial) 5 a u →
    (u.RIP = 0x20001620 ∨ u.RIP = 0x20001674) → selected u
  shortSetup : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x20001620 →
    Advances (returnBoundary initial) 4 a u → selected u
  copy : ∀ {site : Short.CopySite} {a c : RamState} {count : Nat} {i : Fin inputs.size} {sourceOffset position : Nat},
    selected a → Preserved initial a → a.RIP = site.pc → a.regValue .r12 = 0x2000dd60 →
    MemWritable a (pushAddr a) 8 → pushAddr a = stackPtr initial - 528 →
    Advances (returnBoundary initial) 1 a c → stackPtr c = stackPtr initial - 528 →
    CalleePre c (returnBoundary initial) 0x2000dd60 count count 0 → c.regValue .rdx = BitVec.ofNat 64 count →
    count < 2^32 → c.regValue .rsi = inputs[i].address + BitVec.ofNat 64 sourceOffset →
    sourceOffset + count ≤ inputs[i].bytes.size →
    c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 (400 - position) → position + count ≤ 64 →
    ∃ t, selected t ∧ CalleeResult c t (returnBoundary initial) count 0 ∧
      (∀ j < count, t.external[c.regValue .rdi + BitVec.ofNat 64 j]? = c.external[c.regValue .rsi + BitVec.ofNat 64 j]?) ∧
      AgreesExcept (Common.Memory.Copy.copyComponents c count ++ [.reg 4, .rip]) c t
  shortFinish : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x20001631 →
    Advances (returnBoundary initial) 2 a u → selected u
  finish : ∀ {a u} {short : Bool}, selected a → Preserved initial a → a.RIP = finishPC short →
    Advances (returnBoundary initial) 3 a u → selected u
  jump : ∀ {a u}, selected a → stackPtr a = frameBase initial → (a.RIP = 0x20001714 ∨ a.RIP = 0x20001722) →
    Advances (returnBoundary initial) 1 a u → (a.RIP = 0x20001722 → u.RIP = 0x200016da) → selected u
  tailDispatch : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x20001674 →
    Advances (returnBoundary initial) 2 a u → selected u
  moved : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x20001716 → Advances (returnBoundary initial) 1 a u →
    selected u
  fillSetup : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x2000167d →
    Advances (returnBoundary initial) 4 a u → selected u
  fillCount : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x2000168f →
    Advances (returnBoundary initial) 4 a u → selected u
  compressBuffer : ∀ {a c : RamState} {hash : Array UInt32} {bytes : ByteArray}, selected a → Preserved initial a →
    a.RIP = 0x200016a9 → MemWritable a (pushAddr a) 8 → pushAddr a = stackPtr initial - 528 →
    Advances (returnBoundary initial) 1 a c → stackPtr c = stackPtr initial - 528 →
    c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336 → c.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 →
    Common.SHA256.CompressionPre c (returnBoundary initial) hash bytes 1 →
    ∃ t, selected t ∧ Common.SHA256.CompressionResult c t (returnBoundary initial) hash bytes
  filled : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x200016ae →
    Advances (returnBoundary initial) 2 a u → selected u
  select : ∀ {a u} {empty : Bool}, selected a → stackPtr a = frameBase initial → a.RIP = (if empty then 0x20001719 else 0x200016b9) →
    Advances (returnBoundary initial) 3 a u →
    (u.RIP = 0x200016c2 ∨ u.RIP = 0x200016da ∨ u.RIP = 0x20001722) → selected u
  bulkSetup : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x200016c2 →
    Advances (returnBoundary initial) 3 a u → selected u
  compressInput : ∀ {a c : RamState} {hash : Array UInt32} {i : Fin inputs.size} {offset count : Nat},
    selected a → Preserved initial a → a.RIP = 0x200016d5 → MemWritable a (pushAddr a) 8 →
    pushAddr a = stackPtr initial - 528 → Advances (returnBoundary initial) 1 a c → stackPtr c = stackPtr initial - 528 →
    c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336 →
    c.regValue .rsi = inputs[i].address + BitVec.ofNat 64 offset → offset + 64 * count ≤ inputs[i].bytes.size →
    0 < count →
    Common.SHA256.CompressionPre c (returnBoundary initial) hash (inputs[i].bytes.extract offset (offset + 64 * count)) count →
    ∃ t, selected t ∧ Common.SHA256.CompressionResult c t (returnBoundary initial) hash
      (inputs[i].bytes.extract offset (offset + 64 * count))
  tailRegisters : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x200016da →
    Advances (returnBoundary initial) 5 a u → selected u
  tailSetup : ∀ {a u}, selected a → Preserved initial a → a.RIP = 0x200016f0 →
    Advances (returnBoundary initial) 4 a u → selected u

end Hkdf.Proofs.Standard.Update
