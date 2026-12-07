import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Inner
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.InnerPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandMarker
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandBlockCount
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFinalBlock
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page006
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page007
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page009

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.CallFrame Common Common.Machine Common.SHA256 Common.StreamPadding NewExpand NewExpand.Expand Finalize Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev returnedLength : ScalarLoad := ⟨0x2000f995,8,.sib 4 none 0 (.d32 136),64,0⟩
private theorem returnedRow : returnedLength.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev outputPointer : ScalarLoad := ⟨0x2000f320,8,.sib 4 none 0 (.d32 432),64,14⟩
private theorem pointerRow : outputPointer.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev chunkLength : ScalarLoad := ⟨0x2000f328,8,.sib 4 none 0 (.d32 264),64,3⟩
private theorem chunkRow : chunkLength.Registered HkdfBody.table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private theorem selectedFinalBlock {e : Edge} {h ret state initial args entry key length} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (caller : stackPtr entry = stackPtr initial-384)
    (pre : BodyPre entry (returnBoundary initial) key length) : SelectBlock entry (returnBoundary initial) (fun t => ∃ j, Covered v j t) := by
  rintro s block hash n regions running stk avoid sp site pc src bytes eighth words ⟨j,atS⟩
  exact finalBlock v facts atS caller pre running stk avoid sp site pc src bytes eighth words

/-- When the message tail has at least 56 bytes, compress the extra padded block and clear the next 56 bytes. -/
theorem innerPrefix {e : Edge} {h ret state initial args entry s key length message n tick} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (atS : Covered v tick s) (caller : stackPtr entry = stackPtr initial-384)
    {regions : Vector MemoryRegion n} (pre : BodyPre entry (returnBoundary initial) key length)
    (running : Running entry (returnBoundary initial) regions s)
    (stk : Stack.region entry 2264 ∈ regions) (avoid : ∀ r ∈ regions, r.Avoids InProgram)
    (sp : stackPtr s = stackPtr entry-536) (pc : s.RIP = 0x2000f95a) (stream : StreamAt s (stackPtr s+80) message) :
    ∃ t, InnerPrefix.Result entry s t (returnBoundary initial) regions message ∧ ∃ j, Covered v j t := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  apply InnerPrefix.runWith (fun t => ∃ j, Covered v j t) pre running stk avoid sp pc stream
  · exact markInner v facts atS caller pre.call.stack pre.call.stackAvoid stk avoid pre.call.outerBoundary pre.call.stride running sp pc stream
  · rintro a b ⟨j,atA⟩ ip spA two
    have depth : stackPtr a = stackPtr initial-920 := by rw [spA,caller,BitVec.sub_sub]; rfl
    have read := AtFrame.load v facts src returnedLength (atA.atFrame ip depth) returnedRow
      (disp := 136) (offset := 784) (fun _ => rfl) rfl (by decide) (by decide)
    have wrote := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[34]'(by decide)) read
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 34) (by decide)))
      (disp := 72) (offset := 848) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    exact ⟨j+2,atA.1.trans two,wrote.paired⟩
  · exact selectedFinalBlock v facts caller pre
  · rintro c t ⟨j,atC⟩ pcC spC eight
    have depth : stackPtr c = stackPtr initial-920 := by rw [spC,caller,BitVec.sub_sub]; rfl
    have start := atC.atFrame pcC depth
    have zero80 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[42]'(by decide)) start
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 42) (by decide)))
      (disp := 80) (offset := 840) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero88 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[43]'(by decide)) zero80
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 43) (by decide)))
      (disp := 88) (offset := 832) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero96 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[44]'(by decide)) zero88
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 44) (by decide)))
      (disp := 96) (offset := 824) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero104 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[45]'(by decide)) zero96
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 45) (by decide)))
      (disp := 104) (offset := 816) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero112 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[46]'(by decide)) zero104
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 46) (by decide)))
      (disp := 112) (offset := 808) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero120 := AtFrame.storeWord v facts src (HkdfBody.scalarStores008[47]'(by decide)) zero112
      (HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 47) (by decide)))
      (disp := 120) (offset := 800) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have zero128 := AtFrame.storeWord v facts src (HkdfBody.scalarStores009[0]'(by decide)) zero120
      (HkdfBody.registeredScalarStores009 (List.getElem_mem (l := HkdfBody.scalarStores009) (n := 0) (by decide)))
      (disp := 128) (offset := 792) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have branch : GuardOp.Registered HkdfBody.table 0x2000fa44 (.branch .jump 5 ((0xfffff8d7 : BitVec 32).signExtend 64)) :=
      GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
    have last := branchPrefix v facts src (tick := j+7) ⟨zero128.paired,fun here => (zero128.position here).1⟩ branch
    exact ⟨j+8,atC.1.trans eight,last⟩

/-- Increment the block counter, write the encoded bit length, and StreamPadding.run the final inner SHA compression. -/
theorem innerHash {e : Edge} {h ret state initial args entry s key length message hash tick}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (atS : Covered v tick s)
    (caller : stackPtr entry = stackPtr initial-384) (pre : BodyPre entry (returnBoundary initial) key length)
    (positive : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame entry s (returnBoundary initial) length)
    (pc : s.RIP = 0x2000f320) (bytes : (⟨(stackPtr s+80).toNat,56⟩ : MemoryRegion).HasBytes s.external (finalPrefix message))
    (rem : s.regValue .r15 = BitVec.ofNat 64 (message.size % 64)) (blocks : s.regValue .r13 = BitVec.ofNat 64 (message.size/64))
    (words : HashStateAt s (stackPtr s+144) hash) :
    ∃ t, Inner.Result entry s t (returnBoundary initial) length message hash ∧ ∃ j, Covered v j t := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  apply Inner.runWith (fun t => ∃ j, Covered v j t) pre positive limit saved pc bytes rem blocks words
  · intro b l four ipB spB six
    have depth : stackPtr s = stackPtr initial-920 := by
      rw [show stackPtr s = stackPtr entry-536 from saved.sp,caller,BitVec.sub_sub]; rfl
    have ptr := AtFrame.load v facts src outputPointer (atS.atFrame pc depth) pointerRow
      (disp := 432) (offset := 488) (fun _ => rfl) rfl (by decide) (by decide)
    have count := AtFrame.load v facts src chunkLength ptr chunkRow
      (disp := 264) (offset := 656) (fun _ => rfl) rfl (by decide) (by decide)
    have address := AtFrame.reg v facts src count (next := 0x2000f334) (action := .keep)
      (by check_register_row) (fun _ h => h) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have inc := BlockCount.stepAtSlot .filled 0x2000f334 256 664
      (HkdfBody.registeredScalarStores006 (List.getElem_mem (l := HkdfBody.scalarStores006) (n := 47) (by decide)))
      v facts src address (fun _ f => by cases f) (by intro r sp; change stackPtr r+256 = _; rw [sp]; bv_omega)
      (by decide) (by decide)
    have atB : Covered v (tick+4) b := ⟨atS.1.trans four,inc.paired⟩
    have start := atB.atFrame ipB (spB.trans depth)
    have shift := (atB.atPC ipB).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f340) (action := .write (fun _ => False)) (after := fun _ => False)
      (by check_register_row) (fun _ h => h)
    have shifted := RegisterEffect.AtPC.withStack src start shift ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have again := shift.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f344) (action := .write (fun _ => False)) (after := fun _ => False)
      (by check_register_row) (fun _ h => h)
    have reShift := RegisterEffect.AtPC.withStack src shifted again ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have merged := again.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f347) (action := .write GuardOp.live) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    have ored := RegisterEffect.AtPC.withStack src reShift merged ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have swap := merged.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f34a) (action := .keep) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    have calculated := RegisterEffect.AtPC.withStack src ored swap ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
    have main := AtFrame.storeWord v facts src (HkdfBody.scalarStores007[0]'(by decide)) calculated
      (HkdfBody.registeredScalarStores007 (List.getElem_mem (l := HkdfBody.scalarStores007) (n := 0) (by decide)))
      (disp := 136) (offset := 784) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    have copy := AtFrame.storeWord v facts src (HkdfBody.scalarStores007[1]'(by decide)) main
      (HkdfBody.registeredScalarStores007 (List.getElem_mem (l := HkdfBody.scalarStores007) (n := 1) (by decide)))
      (disp := 72) (offset := 848) (fun _ => rfl) rfl rfl rfl ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ rfl
    exact ⟨tick+10,atB.1.trans six,copy.paired⟩
  · exact selectedFinalBlock v facts caller pre

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
