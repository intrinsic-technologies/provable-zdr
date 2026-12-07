import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFrameRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandStackCalls
import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev previousCount : ScalarLoad := ⟨0x2000f934,5,.sib 4 none 0 (.d8 8),64,1⟩
private theorem previousRow : previousCount.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev chunk : ScalarLoad := ⟨0x2000f939,8,.sib 4 none 0 (.d32 264),64,1⟩
private theorem subRow : ArithmeticLoad.Registered HkdfBody.table chunk .sub :=
  ArithmeticLoad.register rfl rfl rfl rfl

private theorem cloneArgs : RegisterEffect.Sequence HkdfBody.table 3 0x2000f94d GuardOp.live 0x2000f958 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f952) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f955) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Save the new remaining length and buffered count and prepare the 144-byte HMAC context clone. -/
theorem counterFinish {e : Edge} {h ret state initial args tick s t} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s) (pc : s.RIP = 0x2000f934)
    (sp : stackPtr s = stackPtr initial-920) (run : Advances (returnBoundary initial) 7 s t) : Covered v (tick+7) t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have loaded := AtFrame.load v facts src previousCount (covered.atFrame pc sp) previousRow
    (disp := 8) (offset := 912) (fun _ => rfl) rfl (by decide) (by decide)
  have rem : AtFrame v (tick+2) 0x2000f941 := by
    apply RegisterEffect.AtPC.withStack src loaded _ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    apply ArithmeticLoad.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src subRow (fun h => Bool.noConfusion h) (live := GuardOp.live)
      ⟨loaded.paired,fun h => (loaded.position h).1⟩
    intro r p k here
    have addr : chunk.addr r = stackPtr initial-656 := by
      change stackPtr r+264 = _
      rw [(loaded.position here).2]
      bv_omega
    rw [addr]
    exact ⟨P256.Proofs.Program.readable_of_grow (P256.Proofs.Program.stack_sub_readable wrap.stack (offset := 656)
      (len := 8) (by decide) (by decide)) (fun a => (here.backed a).1),stackWatch v facts src (off := 656)
      (len := 8) (by decide) (by decide)⟩
  let word : ScalarStore := ⟨0x2000f941,5,.sib 4 none 0 (.d8 8),64,.move (.reg 1)⟩
  have saved := AtFrame.storeWord v facts src word rem
    (HkdfBody.registeredScalarStores008 (x := word) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 31) (by decide)))
    (disp := 8) (offset := 912) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
  let byte : ScalarStore := ⟨0x2000f946,7,.sib 4 none 0 (.d32 335),8,.move (.reg 0)⟩
  have stored := AtFrame.storeByte v facts src byte saved
    (HkdfBody.registeredScalarStores008 (x := byte) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 32) (by decide)))
    (disp := 335) (offset := 585) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact ⟨covered.1.trans run,(cloneArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src (tick := tick+4) ⟨stored.paired,fun h => (stored.position h).1⟩).paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
