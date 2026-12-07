import Hkdf.Proofs.ExpandFromPrk.Chaining
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.StackCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashSetupPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.SHA256 Common.StackSlots ExpandFromPrk Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The first pad's 112 raw ticks reach the inner IV setup with the live saved arguments. -/
theorem innerEntry {e : Edge} {h ret state initial args} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) :
    ∃ s, Covered v 195 s ∧ Running initial s ∧ Arguments initial s ∧ stackPtr s = slot initial 376 ∧
      s.RIP = 0x2000129a ∧ (slotRegion initial 192 64).HasBytes s.external
        (Common.HMAC.xorPad (Common.HMAC.keyBlock args.prk) 0x36) := by
  obtain ⟨_,pre⟩ := facts.valid
  obtain ⟨p,path,running,saved,sp,pad⟩ := expandInnerPadState v facts.call facts.observed facts.machine facts.valid
  obtain ⟨s,steps,ready,ip,_,frame,bytes⟩ := Common.Pad.contract_exact pad
    (Common.Machine.supportedMachine_readyToStep pad.machine) pad.outside
  obtain ⟨runS,argsS,spS,_⟩ := keepPad pre.stack (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 running saved steps ready frame
  have paired := expandInnerPadded v facts.reached facts.endpoint facts.call facts.entry facts.machine
    facts.valid facts.observed facts.footprint
  exact ⟨s,⟨path.trans steps,paired.paired⟩,runS,argsS,spS.trans sp,ip,bytes⟩

def chainSteps (outer : Bool) := (if outer then 8 else 12) + (1+Compression.nonemptySteps 1)

/-- The inner and outer chaining states use the same selected raw compression as the physical prefix. -/
theorem chain {e : Edge} {h ret state initial args tick s block} (outer : Bool) (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (start : Covered v tick s)
    (running : Running initial s) (saved : Arguments initial s) (sp : stackPtr s = slot initial 376)
    (ip : s.RIP = if outer then 0x2000131a else 0x2000129a) (iv : outer = true → padIV s)
    (bytes : (slotRegion initial 192 64).HasBytes s.external block) :
    ∃ t, Covered v (tick+chainSteps outer) t ∧ Running initial t ∧ Arguments initial t ∧
      stackPtr t = slot initial 376 ∧ t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧ padIV t ∧
      MemoryWriteFrame s t (chainingRegions initial outer) ∧ (slotRegion initial 192 64).HasBytes t.external block ∧
      HashStateAt t (slot initial (hashOffset outer)) (compressBlocks NIST.SHA256.initialHash block) ∧
      loadBytes t.external (slot initial (hashOffset outer-32)) 8 = .ok 1 := by
  obtain ⟨_,pre⟩ := facts.valid
  have avoid := (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial facts.machine.2 facts.machine.1
  have outside := (Common.Machine.returnBoundary_valid (Common.Machine.supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  let rows := if outer then outerRows else innerRows
  have registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? rows := by
    cases outer <;> first | exact expandInnerHashRows | exact expandOuterHashRows
  apply chainPadWith outer pre.stack avoid outside _ registered.restrict _ _ running saved sp ip iv bytes
  intro u steps trace runU spU ipU dst input count words pad
  have bounded := trace.mono (fun _ h => stackByte (offset := hashOffset outer) (size := 40) v facts.call pre.stack (by cases outer <;> decide)
    (by cases outer <;> decide) h)
  have coverage : SetupRowsCovered HkdfBody.table rows := by
    cases outer <;> first | exact HashSetup.covered .expandInner | exact HashSetup.covered .expandOuter
  have paired := measuredSetupPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor rows coverage start.1 bounded start.2
  let pc : BitVec 64 := if outer then 0x20001349 else 0x200012e5
  have callState : Covered v (tick+(if outer then 8 else 12)) u := ⟨start.1.trans steps,paired⟩
  have atCall := callState.atPC (pc := pc) ipU
  have row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm (pc+5)) := by
    cases outer <;> exact StackPush.register rfl rfl rfl
  obtain ⟨c,write,one,spC,dstC,inC,_,sha,after⟩ := compressPadForResult outer pre.stack avoid outside
    facts.machine.1.stringStride runU spU ipU dst input count words pad
  have pushed : pushAddr u = slot initial 384 := by change stackPtr u-8 = _; rw [spU,slot,BitVec.sub_sub]; rfl
  obtain ⟨t,elapsed,result,returned⟩ := Compression.stackCall (w := .expand) (by decide) rfl v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint cursor (start.1.trans steps) one write (depth := 376) pushed
    spC (hashOff := hashOffset outer) dstC (inputOff := 192) inC (by decide) (by decide)
    (by cases outer <;> decide) (by cases outer <;> decide) (by decide) (by decide)
    (fun a h page => avoid a h (.inr page)) sha row atCall
  refine ⟨t,?_,after result⟩
  unfold chainSteps
  rw [← Nat.add_assoc]
  exact ⟨(start.1.trans steps).trans elapsed,returned.paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
