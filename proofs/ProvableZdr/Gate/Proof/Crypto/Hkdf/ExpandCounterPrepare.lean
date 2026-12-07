import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFrameRows
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev countLoad : ScalarLoad := ⟨0x2000f8a0,8,.sib 4 none 0 (.d32 256),64,0⟩
private theorem countRow : countLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev tailLoad : ScalarLoad := ⟨0x2000f8c0,8,.sib 4 none 0 (.d32 335),8,0⟩
private theorem tailRow : tailLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

/-- Check that the RFC 5869 counter fits, store its successor byte, and branch on a 63-byte tail. -/
theorem counterPrepare {e : Edge} {h ret state initial args tick s u t} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s) (pc : s.RIP = 0x2000f8a0)
    (sp : stackPtr s = stackPtr initial-920) (four : Advances (returnBoundary initial) 4 s u)
    (spU : stackPtr u = stackPtr initial-920) (ipU : u.RIP = 0x2000f8b9)
    (nine : Advances (returnBoundary initial) 9 s t) : Covered v (tick+9) t := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have loaded := AtFrame.load v facts src countLoad (covered.atFrame pc sp) countRow
    (disp := 256) (offset := 664) (fun _ => rfl) rfl (by decide) (by decide)
  have cmp := AtFrame.reg v facts src loaded (next := 0x2000f8ae) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have addr := AtFrame.reg v facts src cmp (next := 0x2000f8b3) (action := .keep)
    (by check_register_row) (fun _ h => h) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have skip : GuardOp.Registered HkdfBody.table 0x2000f8b3 (.branch (.conditional 4) 6 0x190) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have start := RegisterEffect.AtPC.guardTo (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src ⟨addr.paired,fun h => (addr.position h).1⟩ skip
    ⟨u,covered.1.trans four,ipU⟩
  have middle : Covered v (tick+4) u := ⟨covered.1.trans four,start.paired⟩
  have inc := AtFrame.reg v facts src (middle.atFrame ipU spU) (next := 0x2000f8bc) (action := .keep)
    (by check_register_row) (fun _ h => h) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  let byte : ScalarStore := ⟨0x2000f8bc,4,.sib 4 none 0 (.d8 80),8,.move (.reg 1)⟩
  have stored := AtFrame.storeByte v facts src byte inc
    (HkdfBody.registeredScalarStores008 (x := byte) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 28) (by decide)))
    (disp := 80) (offset := 840) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have old := AtFrame.load v facts src tailLoad stored tailRow
    (disp := 335) (offset := 585) (fun _ => rfl) rfl (by decide) (by decide)
  have checked := AtFrame.reg v facts src old (next := 0x2000f8cc) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have branch : GuardOp.Registered HkdfBody.table 0x2000f8cc (.branch (.conditional 5) 2 0x52) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have path := covered.1.trans nine
  have final := RegisterEffect.AtPC.guardTo (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src (tick := tick+8) ⟨checked.paired,fun h => (checked.position h).1⟩
    branch ⟨t,path,rfl⟩
  exact ⟨path,final.paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
