import Hkdf.Proofs.NewExpand.Expand.Entry
import Hkdf.Proofs.ExpandFromPrk.BodyPre
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private def saves : List StackPush.Site :=
  [⟨0x2000f250,0x2000f251,.reg 5⟩, ⟨0x2000f251,0x2000f253,.reg 15⟩,
   ⟨0x2000f253,0x2000f255,.reg 14⟩, ⟨0x2000f255,0x2000f257,.reg 13⟩,
   ⟨0x2000f257,0x2000f259,.reg 12⟩, ⟨0x2000f259,0x2000f25a,.reg 3⟩]

private theorem saveRows : StackPush.Sequence HkdfBody.table saves 0x2000f250 0x2000f25a := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private abbrev spill (pc : BitVec 64) (disp : BitVec 32) (reg : BitVec 5) : ScalarStore :=
  ⟨pc,8,.sib 4 none 0 (.d32 disp),64,.move (.reg reg)⟩

private theorem lengthCheck : RegisterEffect.Sequence HkdfBody.table 2 0x2000f281 GuardOp.live 0x2000f28e GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f288) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

/-- The expand body's six saves, 488-byte allocation, four argument spills, and length guard. -/
theorem dispatch {e : Edge} {h ret state initial args tick c length} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (atEntry : Covered v tick c)
    (sp : stackPtr c = stackPtr initial-384) (pre : NewExpand.ExpandEntryPre c (returnBoundary initial) length) :
    ∃ t, Covered v (tick+14) t ∧ NewExpand.Expand.DispatchState c t (returnBoundary initial) length := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  let loc (j : Nat) (pc : BitVec 64) (depth : Nat) := StackPush.Located HkdfBody.table (callFrame .expand e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after j GuardOp.live pc depth
  have enter : loc tick 0x2000f250 384 := by
    refine ⟨atEntry.2,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans atEntry.1)
    exact ⟨pre.call.rip,sp⟩
  have pages : (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a h page => (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)
  have saved := saveRows.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src enter pages (by decide) (by decide)
  have sub : RegisterEffect.Registered HkdfBody.table 0x2000f25a 0x2000f261 (.write (fun _ => True)) := by check_register_row
  have subAt : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+6) 0x2000f25a GuardOp.live := ⟨saved.paired,fun here => (saved.position here).1⟩
  have allocated := subAt.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src sub (after := GuardOp.live) (fun _ _ => trivial)
  have frame : loc (tick+7) 0x2000f261 920 := by
    refine ⟨allocated.paired,?_⟩
    intro r p k here
    refine ⟨allocated.rip here,?_⟩
    apply here.afterOne src (fun t _ _ => stackPtr t = stackPtr initial-920) (fun _ old => old)
    intro a b l pred i
    obtain ⟨pos,spA⟩ := saved.position pred
    obtain ⟨_,_,_,_,cur⟩ := pred.cursor src
    obtain ⟨t,q,u,owned,_,_,row,lookup,held,_⟩ := RegisterEffect.reached (w := .expand) (by decide) v facts.reached
      facts.endpoint facts.call facts.machine facts.valid facts.footprint src pred sub (cur.fullCPU.rip.symm.trans pos)
      (saved.paired.2 pred) (output := GuardOp.live) (fun _ _ => trivial) i
    have measured : ∃ row, HkdfBody.table.lookup 0x2000f25a = some row ∧
        ∀ a t : RamState, (row.ramEffect a).Holds a t → stackPtr t = stackPtr a-488 := ⟨_,rfl,fun _ _ h => h.writes⟩
    obtain ⟨_,eq,spStep⟩ := measured
    cases Option.some.inj (lookup.symm.trans eq)
    exact ⟨t,q,u,owned,by rw [spStep _ _ held,spA,BitVec.sub_sub]; rfl⟩
  have move {j pc reg} {offset displacement : Nat} (base : loc j pc 920)
      (row : (spill pc (BitVec.ofNat 32 displacement) reg).Registered HkdfBody.table)
      (addr : ∀ s : RamState, (spill pc (BitVec.ofNat 32 displacement) reg).addr s = stackPtr s+BitVec.ofNat 64 displacement)
      (slot : 920 = offset+displacement) (kept : RegisterEffect.PreservesStack HkdfBody.table pc)
      (fits : offset ≤ Wrapper.expand.stackBudget) (aligned : offset%8=0)
      (room : 8 ≤ offset := by first | decide | omega) : loc (j+1) (pc+8) 920 :=
    RegisterEffect.AtPC.stackMoveAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src _ row base addr slot rfl rfl kept pages fits aligned room
  have a := move (offset := 672) (displacement := 248) (reg := 2) frame
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have b := move (offset := 688) (displacement := 232) (reg := 6) a
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have d := move (offset := 680) (displacement := 240) (reg := 7) b
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have spills := move (offset := 696) (displacement := 224) (reg := 8) d
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have compare := lengthCheck.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src (tick := tick+11) ⟨spills.paired,fun here => (spills.position here).1⟩
  obtain ⟨t,steps,state⟩ := NewExpand.Expand.dispatchExact pre
  refine ⟨t,⟨atEntry.1.trans steps,?_⟩,state⟩
  apply PairedPrefix.extend src compare.paired (by omega)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick+13 := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have branch : (GuardOp.branch (.conditional 3) 2 0x21).Registered HkdfBody.table 0x2000f28e :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  exact GuardOp.reached (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src here branch (cur.fullCPU.rip.symm.trans (compare.rip here)) ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
