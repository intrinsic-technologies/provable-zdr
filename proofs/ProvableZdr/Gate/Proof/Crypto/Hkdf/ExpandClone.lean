import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Clone
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand.Expand.ContextClone Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev cloneLoad (x : Hkdf.Proofs.NewExpand.Expand.ContextClone.Site) : ScalarLoad := ⟨x.pc,x.length,x.mode,64,x.reg⟩
private abbrev cloneStore (x : Hkdf.Proofs.NewExpand.Expand.ContextClone.Site) : ScalarStore := ⟨x.pc,x.length,x.mode,64,.move (.reg x.reg)⟩

private def checked (x : Hkdf.Proofs.NewExpand.Expand.ContextClone.Site) : Prop :=
  match x.access with
  | .stackLoad | .contextLoad => (cloneLoad x).Registered HkdfBody.table
  | .store => (cloneStore x).Registered HkdfBody.table
  | .lea => RegisterEffect.Registered HkdfBody.table x.pc (x.pc + BitVec.ofNat 64 x.length) .keep

private theorem cloneRows (x : Hkdf.Proofs.NewExpand.Expand.ContextClone.Site) (member : x ∈ Hkdf.Proofs.NewExpand.Expand.ContextClone.sites) : checked x := by
  simp only [Hkdf.Proofs.NewExpand.Expand.ContextClone.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
    | exact ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl
    | exact (show RegisterEffect.Registered HkdfBody.table 0x2000f5ac 0x2000f5b4 .keep from by check_register_row)

private def baseDepth : Access → Nat
  | .stackLoad => 920
  | .contextLoad => 192
  | .store => 648
  | .lea => 0

private theorem addOffset (base : BitVec 64) {depth off : Nat} (h : off ≤ depth) :
    base-BitVec.ofNat 64 depth+BitVec.ofNat 64 off = base-BitVec.ofNat 64 (depth-off) := by
  have split : BitVec.ofNat 64 depth = BitVec.ofNat 64 (depth-off)+BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]

/-- Pair all 40 clone instructions. Each non-stack instruction uses the register at its own tick,
including the final load into the register that addressed it. -/
theorem clonePrefix {e : Edge} {h ret state initial args tick s srcPtr} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (sp : stackPtr s = stackPtr initial-920) (context : srcPtr = stackPtr initial-192)
    (observed : Observed (returnBoundary initial) s srcPtr) :
    PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+40) GuardOp.live := by
  obtain ⟨_,pre⟩ := facts.valid
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have pages : (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a h page => (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)
  have order : ∀ j : Fin 40, (Hkdf.Proofs.NewExpand.Expand.ContextClone.sites[j.val]'j.isLt).tick = j.val := by decide
  have bounds : ∀ x ∈ Hkdf.Proofs.NewExpand.Expand.ContextClone.sites, x.offset ≤ baseDepth x.access ∧ baseDepth x.access ≤ Wrapper.expand.stackBudget ∧
      (baseDepth x.access-x.offset)%8 = 0 ∧ (x.access = .store → 8 ≤ baseDepth x.access-x.offset) := by decide
  have walk (n : Nat) (hn : n ≤ 40) : PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+n) GuardOp.live := by
    induction n with
    | zero => exact base.2
    | succ j ih =>
      let x := Hkdf.Proofs.NewExpand.Expand.ContextClone.sites[j]'(by change j < 40; omega)
      have member : x ∈ Hkdf.Proofs.NewExpand.Expand.ContextClone.sites := List.getElem_mem _
      have index : x.tick = j := order ⟨j,by omega⟩
      obtain ⟨r,step,pc,operand⟩ := observed x member
      have elapsed : Advances (returnBoundary initial) (tick+j) initial r := index ▸ base.1.trans step
      have current : Covered v (tick+j) r := ⟨elapsed,ih (by omega)⟩
      have atRow := current.atPC pc
      obtain ⟨off,fit,aligned,room⟩ := bounds x member
      have row := cloneRows x member
      have read (valid : (cloneLoad x).Registered HkdfBody.table) (address : (cloneLoad x).addr r =
          stackPtr initial - BitVec.ofNat 64 (baseDepth x.access - x.offset)) :=
        RegisterEffect.AtPC.stackLoad (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
          facts.valid facts.footprint cursor (cloneLoad x) atRow valid ⟨r,elapsed,address⟩
          (Nat.le_trans (Nat.sub_le _ _) fit) (by rw [show (cloneLoad x).bits = 64 from rfl, show 64 / 8 = (8 : Nat) from by decide]; omega)
      cases kind : x.access with
      | stackLoad =>
        simp only [checked,kind] at row
        simp only [Hkdf.Proofs.NewExpand.Expand.ContextClone.Site.operand,kind] at operand
        exact (read row (by rw [kind]; change _ = stackPtr initial - BitVec.ofNat 64 (920-x.offset)
                            rw [show (cloneLoad x).addr r = stackPtr s + BitVec.ofNat 64 x.offset from operand,sp]
                            exact addOffset _ (by simpa only [kind,baseDepth] using off))).paired
      | contextLoad =>
        simp only [checked,kind] at row
        simp only [Hkdf.Proofs.NewExpand.Expand.ContextClone.Site.operand,kind] at operand
        exact (read row (by rw [kind]; change _ = stackPtr initial - BitVec.ofNat 64 (192-x.offset)
                            rw [show (cloneLoad x).addr r = srcPtr + BitVec.ofNat 64 x.offset from operand,context]
                            exact addOffset _ (by simpa only [kind,baseDepth] using off))).paired
      | store =>
        simp only [checked,kind] at row
        simp only [Hkdf.Proofs.NewExpand.Expand.ContextClone.Site.operand,kind] at operand
        have dst : destination s = stackPtr initial-648 := by change stackPtr s+272 = _; rw [sp]; bv_omega
        have addr : (cloneStore x).addr r = stackPtr initial - BitVec.ofNat 64 (baseDepth x.access-x.offset) := by
          rw [show (cloneStore x).addr r = destination s+BitVec.ofNat 64 x.offset from operand,dst,kind]
          exact addOffset _ (by simpa only [kind,baseDepth] using off)
        exact (RegisterEffect.AtPC.stackMove64 (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
          facts.machine facts.valid facts.footprint cursor (cloneStore x) atRow row rfl rfl ⟨r,elapsed,addr⟩ pages
          (Nat.le_trans (Nat.sub_le _ _) fit) aligned (room kind)).paired
      | lea =>
        simp only [checked,kind] at row
        exact (atRow.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
          facts.valid facts.footprint cursor row (after := GuardOp.live) (fun _ h => h)).paired
  exact walk 40 (Nat.le_refl _)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
