import Hkdf.Proofs.NewExpand.Expand.CompressionSelection
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.StackCall

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Pair the direct SHA call and all of its rounds, for either a stack block or a watched input slice. -/
theorem selectHash {e : Edge} {h ret state initial args tick s pc back count hash bytes}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (pcS : s.RIP = pc) (sp : stackPtr s = stackPtr initial-920) (positive : 0 < count)
    (row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm back))
    (dst : ∀ a, (Component.mem (s.regValue .rdi) 32).Covers a → callFrame .expand e a.toNat)
    (read : ∀ j < 64*count, v.watch (s.regValue .rsi + BitVec.ofNat 64 j)) :
    NewExpand.Expand.SelectCompression (returnBoundary initial) s hash bytes count
      (fun t => Covered v (tick+(1+Compression.nonemptySteps count)) t) := by
  intro c one write stack hashPtr dataPtr pre
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have slot : pushAddr s = stackPtr initial-928 := by rw [pushAddr,sp,BitVec.sub_sub]; rfl
  have start : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) 0x200095c0 GuardOp.live := by
    apply RegisterEffect.AtPC.advance src (base.atPC pcS)
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans base.1)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,rd,held,_⟩ := StackPush.reached (w := .expand) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src here row (cur.fullCPU.rip.symm.trans pcS) (base.2.2 here)
      ⟨write.low,write.mem,write.tables⟩ (fun _ hit => stackBytesInsideEntry (im := .hkdf) .expand v wrapper.stack
        (offset := 928) (bytes := 8) (by decide) (by decide) (slot ▸ hit)) i
    exact ⟨t,q,u,owned,rd,held.rip⟩
  have spC := stack.trans slot
  have path := base.1.trans one
  obtain ⟨t,run,result,paired⟩ := Compression.physicalInvocation (w := .expand) (by decide) rfl v facts.reached
    facts.endpoint facts.call facts.machine facts.valid facts.footprint src (depth := 920) pre positive path spC
    (fun a h page => (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)) (by decide) (by decide)
    (fun _ hit => .inr (.inl (stackInside v facts.call wrapper.stack (depth := 928) (by decide) spC hit)))
    (by rw [hashPtr]; exact dst) (by rw [dataPtr]; exact read) start
  exact ⟨t,result,by simpa only [Nat.add_assoc] using (show Covered v ((tick+1)+Compression.nonemptySteps count) t from
    ⟨path.trans run,paired.paired⟩)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
