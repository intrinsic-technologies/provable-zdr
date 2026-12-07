import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractStart
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Call

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.CallFrame Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Inside the Standard extract body RSP stays 520 bytes below the wrapper entry. -/
abbrev AtFrame {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) :=
  StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick GuardOp.live pc 520

theorem Covered.atFrame {e : Edge} {initial tick s pc} {v : EntryView e.after initial}
    (start : Covered v tick s) (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial-520) : AtFrame v tick pc := by
  refine ⟨start.2,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans start.1)
  exact ⟨ip,sp⟩

namespace AtFrame
variable {e : Edge} {h ret state initial args f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include facts src

theorem load {tick disp offset} (x : ScalarLoad) (atPC : AtFrame v tick x.pc)
    (row : x.Registered HkdfBody.table) (address : ∀ r : RamState, x.addr r = stackPtr r+BitVec.ofNat 64 disp)
    (slot : 520 = offset + disp) (other : x.dst ≠ 4) (top : x.bits/8 ≤ offset+8) :
    AtFrame v (tick+1) (x.pc+BitVec.ofNat 64 x.length) :=
  RegisterEffect.AtPC.stackLoadAtDepth (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src x row atPC address slot other (by change offset ≤ 1792; omega) top

theorem storeByte {tick disp offset} (x : ScalarStore) {val : StoreSource x.bits} (atPC : AtFrame v tick x.pc)
    (row : x.Registered HkdfBody.table) (address : ∀ r : RamState, x.addr r = stackPtr r+BitVec.ofNat 64 disp)
    (slot : 520 = offset+disp) (width : x.bits = 8) (move : x.op = .move val)
    (kept : RegisterEffect.PreservesStack HkdfBody.table x.pc) (room : 1 ≤ offset := by first | decide | omega) :
    AtFrame v (tick+1) (x.pc+BitVec.ofNat 64 x.length) := by
  obtain ⟨_,wrap⟩ := facts.valid
  apply RegisterEffect.AtPC.withStack src atPC _ kept
  apply RegisterEffect.AtPC.stackMoveWritable (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src x ⟨atPC.paired,fun h => (atPC.position h).1⟩ row move (offset := offset)
  · intro r p k here
    rw [address,(atPC.position here).2,slot,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]
  · rw [width,show 8/8 = (1 : Nat) by decide]
    exact stack_writable1 (offset := offset) wrap.stack (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
      (fun _ h => h) (by change offset ≤ 1792; omega)
  · change offset ≤ 1792; omega
  · rw [width]; exact room

end AtFrame
end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
