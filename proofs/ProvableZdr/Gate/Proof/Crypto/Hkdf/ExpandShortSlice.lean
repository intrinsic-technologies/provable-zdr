import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Short
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCopyObserved
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Common Hkdf.Spec.Program Common.Machine Common.CallFrame NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem bufferedArguments : RegisterEffect.Sequence HkdfBody.table 4 0x2000f6f0 GuardOp.live 0x2000f701 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f6f4) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f6fb) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f6fe) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- A short descriptor fits in the active SHA buffer. Pair the argument setup, complete memcpy,
and update the single byte holding the new buffer length. -/
theorem bufferedSlice {e : Edge} {h ret state initial args tick c s key previous info ptr address length}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (base : Covered v tick s) (pc : s.RIP = 0x2000f6f0) (stack : stackPtr s = stackPtr initial-920)
    (pre : SlicePre c (returnBoundary initial) key info ptr address length)
    (saved : SavedFrame c s (returnBoundary initial) length) (pos : 0 < length) (limit : length ≤ 8160)
    (hash : HmacAt s (stackPtr s + 272) key previous) (source : s.regValue .rbx = ptr)
    (count : s.regValue .rbp = BitVec.ofNat 64 info.size) (offset : s.regValue .r14 = BitVec.ofNat 64 (previous.size%64))
    (target : s.regValue .r12 = 0x2000dd60) (short : previous.size%64 + info.size < 64)
    (watch : ∀ j < info.size, v.watch (ptr+BitVec.ofNat 64 j)) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ (∃ j, Covered v j t) ∧
      SavedFrame c t (returnBoundary initial) length ∧ t.RIP = 0x2000f70f ∧
      HmacAt t (stackPtr t+272) key (previous ++ info) ∧ t.regValue .r12 = s.regValue .r12 ∧
      t.regValue .r13 = s.regValue .r13 ∧ slot t 440 = slot s 440 ∧
      MemoryWriteFrame s t (Info.Short.footprint (stackPtr s) (previous.size%64) info.size) := by
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  obtain ⟨n,t,run,sv,ip,hashT,copy,cursor,slotT,frame,u,b,four,su,ipc,func,observed,ipB,spB,endRun⟩ :=
    Info.Short.absorbObserved pre saved pos limit pc hash source count offset target short
  have setup := bufferedArguments.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (base.atPC pc)
  have entered : Covered v (tick+4) u := ⟨base.1.trans four,setup.paired⟩
  have spU := su.trans stack
  let depth := 648-previous.size%64
  have address : stackPtr u+272+BitVec.ofNat 64 (previous.size%64) = stackPtr initial-BitVec.ofNat 64 depth := by
    dsimp only [depth]
    rw [spU, ← BitVec.ofNat_sub_ofNat_of_le 648 (previous.size%64) (by omega) (by omega)]
    bv_omega
  have out (a) (hit : (Component.mem (stackPtr u+272+BitVec.ofNat 64 (previous.size%64)) info.size).Covers a) :
      callFrame .expand e a.toNat := by
    apply stackBytesInsideEntry (im := .hkdf) .expand v wrapper.stack (offset := depth) (bytes := info.size)
    · change 648-previous.size%64 ≤ 2648
      omega
    · dsimp [depth]; omega
    · rwa [address] at hit
  have row : RegisterCall.Registered 0x2000f701 0x2000f704 12 := StackRow.register rfl rfl rfl
  obtain ⟨j,returned⟩ := copyObserved v facts entered ipc row func (depth := 920) spU (by decide) observed (by omega) watch out
  let loc := StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  have before : loc j GuardOp.live 0x2000f704 920 := by
    refine ⟨returned.2,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans returned.1)
    exact ⟨ipB,spB.trans stack⟩
  have add : RegisterEffect.Registered HkdfBody.table 0x2000f704 0x2000f707 (.write (fun _ => True)) := by check_register_row
  have next := (returned.atPC ipB).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src add (after := GuardOp.live) (fun _ _ => trivial)
  have lengthAt := RegisterEffect.AtPC.withStack src before next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  let x : ScalarStore := ⟨0x2000f707,8,.sib 4 none 0 (.d32 335),8,.move (.reg 5)⟩
  have wrote := RegisterEffect.AtPC.stackMoveWritable (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src x next (HkdfBody.registeredScalarStores008 (x := x) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 20) (by decide)))
    rfl (offset := 585) (fun here => by
      change stackPtr _ + 335 = stackPtr initial-585
      rw [(lengthAt.position here).2]
      bv_omega)
    (by rw [show x.bits = 8 from rfl, show 8 / 8 = (1 : Nat) by decide]; exact stack_writable1 (offset := 585) wrapper.stack (wrapper.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 (fun _ h => h) (by decide))
    (by decide) (by decide)
  exact ⟨n,t,run,⟨j+2,returned.1.trans endRun,wrote.paired⟩,sv,ip,hashT,copy,cursor,slotT,frame⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
