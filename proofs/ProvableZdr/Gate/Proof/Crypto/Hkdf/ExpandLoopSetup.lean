import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import Hkdf.Proofs.NewExpand.Expand.Positive.Setup
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev load (pc : BitVec 64) (dst : BitVec 5) (off : Nat) : ScalarLoad :=
  ⟨pc,8,.sib 4 none 0 (.d32 (BitVec.ofNat 32 off)),64,dst⟩

private abbrev store (pc : BitVec 64) (len : Nat) (off : Nat) (value : StoreSource 64) : ScalarStore :=
  ⟨pc,len,.sib 4 none 0 (.d32 (BitVec.ofNat 32 off)),64,.move value⟩

/-- The positive-length branch loads the cached slice bounds and sets up the first RFC 5869 round. -/
theorem loopSetup {e : Edge} {h ret state initial args tick c s key info length} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s) (caller : stackPtr c = stackPtr initial-384)
    (pre : BodyPre c (returnBoundary initial) key length) (saved : NewExpand.Expand.DispatchState c s (returnBoundary initial) length)
    (pos : 0 < length) (bound : length ≤ 8160) :
    ∃ t, Covered v (tick+15) t ∧ NewExpand.Expand.LoopState c t (returnBoundary initial) key info length 0 := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  let loc (j : Nat) (pc : BitVec 64) (live : StatusFlag → Prop) := StackPush.Located HkdfBody.table
    (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j live pc 920
  have start : loc tick 0x2000f2b1 GuardOp.live := by
    refine ⟨covered.2,?_⟩
    intro r p k reached
    cases Option.some.inj (reached.rawAdvances.1.symm.trans covered.1)
    exact ⟨by simpa only [Nat.ne_of_gt pos,Nat.not_lt.mpr bound,or_self,↓reduceIte] using saved.pc,
      by rw [show stackPtr s = stackPtr c - 536 from saved.sp,caller,BitVec.sub_sub]; rfl⟩
  have reg {j pc next live after action} (base : loc j pc live) (row : RegisterEffect.Registered HkdfBody.table pc next action)
      (keep : RegisterEffect.PreservesStack HkdfBody.table pc) (flags : action.supplies live after) : loc (j+1) next after := by
    apply RegisterEffect.AtPC.withStack src base _ keep
    have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after j pc live := ⟨base.paired,fun h => (base.position h).1⟩
    exact atPC.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src row flags
  have read {j pc live dst offset disp} (base : loc j pc live) (row : (load pc dst disp).Registered HkdfBody.table)
      (addr : ∀ r : RamState, (load pc dst disp).addr r = stackPtr r + BitVec.ofNat 64 disp)
      (slot : 920 = offset+disp) (other : dst ≠ 4) (fit : offset ≤ Wrapper.expand.stackBudget) : loc (j+1) (pc+8) live :=
    RegisterEffect.AtPC.stackLoadAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src _ row base addr slot other fit (by rw [show (load pc dst disp).bits = 64 from rfl,show 64 / 8 = (8 : Nat) by decide]; omega)
  have pages : (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a h page => (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)
  have write {j pc live len offset disp val} (base : loc j pc live) (row : (store pc len disp val).Registered HkdfBody.table)
      (addr : ∀ r : RamState, (store pc len disp val).addr r = stackPtr r + BitVec.ofNat 64 disp)
      (slot : 920 = offset+disp) (kept : RegisterEffect.PreservesStack HkdfBody.table pc)
      (fits : offset ≤ Wrapper.expand.stackBudget) (align : offset%8=0)
      (room : 8 ≤ offset := by first | decide | omega) : loc (j+1) (pc+BitVec.ofNat 64 len) live :=
    RegisterEffect.AtPC.stackMoveAtDepth (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src _ row base addr slot rfl rfl kept pages fits align room
  let noflags := fun _ : StatusFlag => False
  have moved := reg (next := 0x2000f2b4) (after := GuardOp.live) (action := .keep)
    start (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have ctx := read (dst := 0) (offset := 680) (disp := 240) moved
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have inner := reg (next := 0x2000f2c0) (after := GuardOp.live) (action := .keep) ctx
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have innerSaved := write (len := 8) (offset := 496) (disp := 424) (val := .reg 1) inner
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have count := read (dst := 1) (offset := 672) (disp := 248) innerSaved
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have scaled := reg (next := 0x2000f2d4) (after := noflags) (action := .write (fun _ => False)) count
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h.elim)
  let x := load 0x2000f2d4 1 232
  have add : ArithmeticLoad.Registered HkdfBody.table x .add := ArithmeticLoad.register rfl rfl rfl rfl
  have endPtr : loc (tick+7) 0x2000f2dc GuardOp.live := by
    apply RegisterEffect.AtPC.withStack src scaled _ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    apply ArithmeticLoad.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src add (fun h => Bool.noConfusion h)
      (live := noflags) ⟨scaled.paired,fun h => (scaled.position h).1⟩
    intro r p k here
    have addr : x.addr r = stackPtr initial-688 := by
      change stackPtr r+232 = stackPtr initial-688
      rw [(scaled.position here).2]
      bv_omega
    have word := P256.Proofs.Program.stack_sub_readable wrapper.stack (offset := 688) (len := 8) (by decide) (by decide)
    have rd : MemReadable r (x.addr r) 8 := addr ▸ P256.Proofs.Program.readable_of_grow word (fun a => (here.backed a).1)
    refine ⟨rd,?_⟩
    intro j hj
    apply ScalarStore.watchFootprint facts.footprint src (keyResidentAtCall .expand v facts.reached facts.endpoint facts.call facts.footprint)
    · have low := rd.low
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
      omega
    · apply stackBytesInside .expand v facts.call wrapper.stack (offset := 688) (bytes := 8) (by decide) (by decide)
      exact addr ▸ (show (Component.mem (x.addr r) 8).Covers _ from ⟨j,hj,rfl⟩)
  have endSaved := write (len := 8) (offset := 480) (disp := 440) (val := .reg 1) endPtr
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have outer := reg (next := 0x2000f2e8) (after := GuardOp.live) (action := .write (fun _ => True)) endSaved
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ _ => trivial)
  have outerSaved := write (len := 8) (offset := 504) (disp := 416) (val := .reg 0) outer
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have clear := reg (next := 0x2000f2f2) (after := GuardOp.live) (action := .write GuardOp.live) outerSaved
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have memcpy := reg (next := 0x2000f2f9) (after := GuardOp.live) (action := .keep) clear
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have length := read (dst := 5) (offset := 696) (disp := 224) memcpy
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) rfl (by decide) (by decide)
  have counter := write (len := 12) (offset := 664) (disp := 256) (val := .imm 0) length
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) (fun _ => rfl) rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by decide) rfl
  have atJump : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+14) 0x2000f30d GuardOp.live := ⟨counter.paired,fun h => (counter.position h).1⟩
  have jump : GuardOp.Registered HkdfBody.table 0x2000f30d (.branch .jump 5 0x274) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have loop := atJump.guard (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (next := 0x2000f586) jump (fun _ => rfl)
  obtain ⟨t,steps,_,head⟩ := NewExpand.Expand.startLoopObserved (info := info) _
    (_root_.Crypto.BlockRow.ignore NewExpand.Expand.positiveSetupRows).checked pre saved pos bound
  exact ⟨t,⟨covered.1.trans steps,loop.paired⟩,head⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
