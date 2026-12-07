import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Compression.Bulk
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandHashArguments
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCopyObserved
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Common Hkdf.Spec.Program Common.Machine Common.CallFrame Common.SHA256 NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem copyArgs : RegisterEffect.Sequence HkdfBody.table 3 0x2000f7cd GuardOp.live 0x2000f7db GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f7d5) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f7d8) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Split the input into a whole-block prefix and a residual suffix. Store the suffix length
and prepare its memcpy arguments. The AND operations define all live status flags. -/
theorem residualArgs {e : Edge} {h ret state initial args tick s u}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : CountCovered v tick s)
    (pc : s.RIP = 0x2000f7ae) (sp : stackPtr s = stackPtr initial-920)
    (raw : Advances (returnBoundary initial) 9 s u) : Covered v (tick+9) u := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  let loc (j : Nat) (pc : BitVec 64) (live : StatusFlag → Prop) := StackPush.Located HkdfBody.table
    (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j live pc 920
  have start : loc tick 0x2000f7ae sizeFlag := by
    refine ⟨base.2,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans base.1)
    exact ⟨pc,sp⟩
  have reg {j pc next live after action} (state : loc j pc live)
      (row : RegisterEffect.Registered HkdfBody.table pc next action)
      (keep : RegisterEffect.PreservesStack HkdfBody.table pc) (flags : action.supplies live after) : loc (j+1) next after := by
    have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after j pc live := ⟨state.paired,fun here => (state.position here).1⟩
    exact RegisterEffect.AtPC.withStack src state (atPC.step (w := .expand) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src row flags) keep
  have a := reg (next := 0x2000f7b1) (after := sizeFlag) (action := .keep) start (by check_register_row)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have b := reg (next := 0x2000f7bb) (after := sizeFlag) (action := .keep) a (by check_register_row)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have whole := reg (next := 0x2000f7be) (after := GuardOp.live) (action := .write GuardOp.live) b (by check_register_row)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have tail := reg (next := 0x2000f7c2) (after := GuardOp.live) (action := .write GuardOp.live) whole (by check_register_row)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ h => h)
  have address := reg (next := 0x2000f7c5) (after := GuardOp.live) (action := .write (fun _ => True)) tail
    (by check_register_row) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (fun _ _ => trivial)
  let x : ScalarStore := ⟨0x2000f7c5,8,.sib 4 none 0 (.d32 335),8,.move (.reg 15)⟩
  have stored := RegisterEffect.AtPC.stackMoveWritable (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src x (tick := tick+5) (live := GuardOp.live)
    ⟨address.paired,fun here => (address.position here).1⟩
    (HkdfBody.registeredScalarStores008 (x := x) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 24) (by decide))) rfl (offset := 585) (by
      intro r p k here; change stackPtr r+335 = _; rw [(address.position here).2]; bv_omega)
    (by rw [show x.bits = 8 from rfl, show 8 / 8 = (1 : Nat) by decide]; exact stack_writable1 (offset := 585) wrap.stack (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 (fun _ h => h) (by decide))
    (by decide) (by decide)
  exact ⟨base.1.trans raw,(copyArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src stored).paired⟩

/-- Pair the optional bulk SHA call and the residual memcpy on the selected descriptor. -/
theorem bulkSlice {e : Edge} {h ret state initial args tick c s key info message ptr address length offset}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : CountCovered v tick s)
    (stack : stackPtr s = stackPtr initial-920) (pre : SlicePre c (returnBoundary initial) key info ptr address length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame c s (returnBoundary initial) length)
    (hmac : HmacAt s (stackPtr s+272) key message) (aligned : message.size%64 = 0) (fits : offset ≤ info.size)
    (pc : s.RIP = if (info.size-offset)/64 = 0 then 0x2000f7ae else 0x2000f796)
    (rbx : s.regValue .rbx = ptr+BitVec.ofNat 64 offset) (r15 : s.regValue .r15 = BitVec.ofNat 64 (info.size-offset))
    (rdx : s.regValue .rdx = BitVec.ofNat 64 ((info.size-offset)/64)) (target : s.regValue .r12 = 0x2000dd60)
    (watch : ∀ j < info.size, v.watch (ptr+BitVec.ofNat 64 j)) :
    ∃ t, SavedFrame c t (returnBoundary initial) length ∧ (∃ fuel, Advances (returnBoundary initial) fuel s t) ∧
      t.RIP = 0x2000f7de ∧ t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = s.regValue .r13 ∧
      MemoryWriteFrame s t (Info.longRegions s) ∧
      HmacAt t (stackPtr t+272) key (message ++ info.extract offset info.size) ∧ ∃ j, Covered v j t := by
  obtain ⟨_,wrap⟩ := facts.valid
  apply Info.bulkInfoBlocksWith (fun t => ∃ j, CountCovered v j t) (fun t => ∃ j, Covered v j t)
    ⟨tick,base⟩ _ _ pre pos limit saved hmac aligned fits pc rbx r15 rdx target
  · intro u hash block positive three sp pcU dst input
    exact bulkHash v facts base (by simpa [Nat.ne_of_gt positive] using pc) stack positive three sp pcU dst input watch (by omega)
  · rintro y u t ⟨j,paired⟩ pcY spY nine spU ip fn dst src obs
    have before := residualArgs v facts paired pcY (spY.trans stack) nine
    have row : RegisterCall.Registered 0x2000f7db 0x2000f7de 12 := StackRow.register rfl rfl rfl
    apply copyObserved v facts before ip row fn (depth := 920) (spU.trans (spY.trans stack)) (by decide) obs (by omega)
    · intro k hk
      rw [src,BitVec.add_assoc,← BitVec.ofNat_add]
      exact watch _ (by omega)
    · have addr : u.regValue .rdi = stackPtr initial-648 := by rw [dst,spU,spY,stack]; bv_omega
      intro a hit
      apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 648) (bytes := (info.size-offset)%64)
        (by decide) (by omega)
      rwa [addr] at hit

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
