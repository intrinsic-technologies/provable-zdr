import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Prepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCompare
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand Spec Spec.Gate
attribute [local instance] bodyBindings

theorem branchPrefix {e : Edge} {h ret state initial args f g n m tick pc op} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live) (row : GuardOp.Registered HkdfBody.table pc op) :
    PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live := by
  apply PairedPrefix.extend src base.paired (Nat.le_succ _)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  exact GuardOp.reached (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src here row (cur.fullCPU.rip.symm.trans (base.rip here)) ready i

private abbrev tableLoad : ScalarLoad := ⟨0x2000f6da,8,.sib 4 none 0 (.d32 232),64,13⟩

private theorem tableLoadRow : tableLoad.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

/-- Save the output pointer, check the nonempty descriptor table and load its cursor. -/
theorem descriptorHead {e : Edge} {h ret state initial args tick s t} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (ip : s.RIP = 0x2000f6c3) (stack : stackPtr s = stackPtr initial-920)
    (run : Advances (returnBoundary initial) 5 s t)
    (middle : ∃ u, Advances (returnBoundary initial) 3 s u ∧ stackPtr u = stackPtr s ∧ u.RIP = 0x2000f6da) :
    Covered v (tick+5) t := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  let loc (j : Nat) (pc : BitVec 64) := StackPush.Located HkdfBody.table (callFrame .expand e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after j GuardOp.live pc 920
  have start : loc tick 0x2000f6c3 := by
    refine ⟨base.2,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans base.1)
    exact ⟨ip,stack⟩
  have pages : (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a h page => (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)
  let dst : ScalarStore := ⟨0x2000f6c3,8,.sib 4 none 0 (.d32 432),64,.move (.reg 15)⟩
  have saved := RegisterEffect.AtPC.stackMoveAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src dst (HkdfBody.registeredScalarStores008 (x := dst)
      (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 19) (by decide)))
    start (displacement := 432) (offset := 488) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    pages (by decide) rfl
  have cmp := DescriptorCompare.count.atDepth v facts src saved
  have taken : GuardOp.Registered HkdfBody.table 0x2000f6d4 (.branch (.conditional 4) 6 0x1c6) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have three := branchPrefix v facts src ⟨cmp.paired,fun h => (cmp.position h).1⟩ taken
  obtain ⟨u,steps,sp,ipU⟩ := middle
  have table : loc (tick+3) 0x2000f6da := by
    refine ⟨three,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans (base.1.trans steps))
    exact ⟨ipU,sp.trans stack⟩
  have cursor := RegisterEffect.AtPC.stackLoadAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src tableLoad tableLoadRow
    table (displacement := 232) (offset := 688) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have jump : GuardOp.Registered HkdfBody.table 0x2000f6e2 (.branch .jump 2 0x3d) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have atJump : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+4) 0x2000f6e2 GuardOp.live := ⟨cursor.paired,fun h => (cursor.position h).1⟩
  exact ⟨base.1.trans run,branchPrefix v facts src atJump jump⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
