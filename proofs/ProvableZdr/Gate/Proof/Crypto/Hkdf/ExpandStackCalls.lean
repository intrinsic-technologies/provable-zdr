import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCopyObserved
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandHashCall

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

theorem stackWatch {e : Edge} {h ret state initial args f g n m off len} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (fit : off ≤ Wrapper.expand.stackBudget) (top : len ≤ off+8) :
    ∀ j < len, v.watch (stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
  obtain ⟨_,wrap⟩ := facts.valid
  have rd := P256.Proofs.Program.stack_sub_readable wrap.stack (offset := off) (len := len) fit top
  intro j hj
  apply ScalarStore.watchFootprint facts.footprint src (keyResidentAtCall .expand v facts.reached facts.endpoint facts.call facts.footprint)
  · have low := rd.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
    omega
  · exact stackBytesInside .expand v facts.call wrap.stack fit top ⟨j,hj,rfl⟩

/-- Pair an indirect memcpy whose source and destination are both inside the expand stack. -/
theorem copyStack {e : Edge} {h ret state initial args tick s t pc back reg size reserve readOff writeOff}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s)
    (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial-920) (row : RegisterCall.Registered pc back reg)
    (target : (Operand.reg reg : Operand 64).read s = 0x2000dd60)
    (read : s.regValue .rsi = stackPtr initial - BitVec.ofNat 64 readOff)
    (write : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 writeOff)
    (rf : readOff ≤ 2648) (rt : size ≤ readOff+8) (wf : writeOff ≤ 2648) (wt : size ≤ writeOff)
    (observed : CopyInvocation (returnBoundary initial) s t (s.regValue .rsi) (s.regValue .rdi) size reserve) :
    ∃ j, Covered v j t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  apply copyObserved v facts covered ip row target (depth := 920) sp (by decide) observed (by omega)
  · rw [read]; exact stackWatch v facts src rf rt
  · intro a hit
    apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack wf wt
    rwa [write] at hit

/-- Select a one-block SHA invocation on the specified stack buffer and chaining words. -/
theorem hashStack {e : Edge} {h ret state initial args tick s pc back words bytes readOff writeOff}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s)
    (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial-920)
    (row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm back))
    (read : s.regValue .rsi = stackPtr initial - BitVec.ofNat 64 readOff)
    (write : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 writeOff)
    (rf : readOff ≤ 2648) (rt : 64 ≤ readOff+8) (wf : writeOff ≤ 2648) (wt : 32 ≤ writeOff) :
    SelectCompression (returnBoundary initial) s words bytes 1 (fun t => ∃ j, Covered v j t) := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  intro c one written stack dst input pre
  obtain ⟨t,result,state⟩ := selectHash v facts covered ip sp (by decide : 0 < 1) row
    (by rw [write]; exact fun a h => stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack wf wt h)
    (by rw [read]; exact stackWatch v facts src rf rt) one written stack dst input pre
  exact ⟨t,result,_,state⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
