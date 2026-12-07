import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page007
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.StartInfo
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandClone
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Bound the round's chunk length, clone the initialized HMAC context, and take the first-round branch. -/
theorem roundPrefix {e : Edge} {h ret state initial args tick s t} {c : RamState} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (sp : stackPtr s = stackPtr initial-920) (pc : s.RIP = 0x2000f586)
    (ctx : c.regValue .rdi = stackPtr initial-192)
    (traced : ∃ a b, Advances (returnBoundary initial) 5 s a ∧ stackPtr a = stackPtr s ∧
      NewExpand.Expand.ContextClone.Observed (returnBoundary initial) a (c.regValue .rdi) ∧
      Advances (returnBoundary initial) 40 a b ∧ b.RIP = 0x2000f66c ∧ Advances (returnBoundary initial) 2 b t) :
    Covered v (tick+47) t := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  let loc (j : Nat) (ip : BitVec 64) := StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after j GuardOp.live ip 920
  have start : loc tick 0x2000f586 := by
    refine ⟨base.2,?_⟩
    intro r p k reached
    cases Option.some.inj (reached.rawAdvances.1.symm.trans base.1)
    exact ⟨pc,sp⟩
  have reg {j ip next action} (old : loc j ip) (row : RegisterEffect.Registered HkdfBody.table ip next action)
      (keep : RegisterEffect.PreservesStack HkdfBody.table ip) (flags : action.supplies GuardOp.live GuardOp.live) :
      loc (j+1) next := by
    have first : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after j ip GuardOp.live := ⟨old.paired,fun h => (old.position h).1⟩
    exact RegisterEffect.AtPC.withStack src old (first.step (w := .expand) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src row flags) keep
  have pages : (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a h page => (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)
  have compared := reg (next := 0x2000f58a) (action := .write (fun _ => True)) start
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ _ => trivial)
  have bound := reg (next := 0x2000f58f) (action := .keep) compared
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  let saved : ScalarStore := ⟨0x2000f58f,5,.sib 4 none 0 (.d8 8),64,.move (.reg 5)⟩
  have kept := RegisterEffect.AtPC.stackMoveAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src saved
    (HkdfBody.registeredScalarStores007 (x := saved) (List.getElem_mem (l := HkdfBody.scalarStores007)
      (n := 42) (by decide)))
    bound (displacement := 8) (offset := 912) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    pages (by decide) rfl
  have minimum : loc (tick+4) 0x2000f598 := by
    apply RegisterEffect.AtPC.withStack src kept _ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    exact cmovBelowAt (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src ⟨kept.paired,fun h => (kept.position h).1⟩ (dst := 1) (srcReg := 5)
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)
  let chunk : ScalarStore := ⟨0x2000f598,8,.sib 4 none 0 (.d32 264),64,.move (.reg 1)⟩
  have setup := RegisterEffect.AtPC.stackMoveAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src chunk
    (HkdfBody.registeredScalarStores007 (x := chunk) (List.getElem_mem (l := HkdfBody.scalarStores007)
      (n := 43) (by decide)))
    minimum (displacement := 264) (offset := 656) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    pages (by decide) rfl
  obtain ⟨a,b,length,spA,observed,copy,ipB,skip⟩ := traced
  have pathA := base.1.trans length
  have paired := clonePrefix v facts (tick := tick+5) ⟨pathA,setup.paired⟩ (spA.trans sp) ctx observed
  have cloned : Covered v (tick+45) b := ⟨pathA.trans copy,paired⟩
  have test : RegisterEffect.Registered HkdfBody.table 0x2000f66c 0x2000f66e (.write GuardOp.live) := by check_register_row
  have zero := (cloned.atPC ipB).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src test (after := GuardOp.live) (fun _ h => h)
  refine ⟨cloned.1.trans skip,?_⟩
  apply PairedPrefix.extend src zero.paired (by omega)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick+46 := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have branch : GuardOp.Registered HkdfBody.table 0x2000f66e (.branch (.conditional 4) 2 0x53) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  exact GuardOp.reached (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src here branch (cur.fullCPU.rip.symm.trans (zero.rip here)) ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
