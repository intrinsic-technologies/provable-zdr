import Hkdf.Proofs.ExpandFromPrk.Assemble
import Hkdf.Proofs.ExpandFromPrk.EnterBody
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDigests
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandPackRows
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.StackSlots ExpandFromPrk Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private theorem packLoop {u : RamState} (ready : ReadyToStep u) (loaded : ProgramLoaded u)
    (pre : Common.Instructions.RepMovsq.RepMovsqPre 0x200013e1 u) (count : (rcx.read u).toNat = 10) :
    CopySite.words.loop u 10 := by
  have code := programText_slice (programLoaded_codeIn loaded) 0x13e1 [0xf3,0x48,0xa5] (by decide) (by decide +kernel)
  have rc : rcx.read u = BitVec.ofNat 64 10 := BitVec.eq_of_toNat_eq count
  refine ⟨ready.midRep,pre.df,pre.rip ▸ code.bytesAt,pre.rip ▸ code.low (by decide) (by decide),rc,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [count,pre.rip] using pre.srcLow
    | simpa only [count,pre.rip] using pre.dstLow
    | simpa only [count,pre.rip] using pre.srcMem
    | simpa only [count,pre.rip] using pre.dstMem
    | simpa only [count,pre.rip] using pre.disjoint
    | simpa only [count,pre.rip] using pre.dstTables
    | simpa only [count,pre.rip] using pre.dstCode

abbrev bodyTick := digestTick + 24 + 10 + 5 + 1

/-- Pack both pad digests, execute all ten MOVSQ iterations, and enter the expand body. -/
theorem bodyEntry {e : Edge} {h ret state initial args} (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) :
    ∃ c, Covered v bodyTick c ∧ ReadyBody initial c args.prk := by
  obtain ⟨_,pre⟩ := facts.valid
  have avoid := (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial facts.machine.2 facts.machine.1
  have outside := (Common.Machine.returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  obtain ⟨s,start,running,saved,sp,ip,words⟩ := digests v facts
  obtain ⟨u,t,pack,trace,rd,loaded,rep,count,input,dst,iterations,runT,argsT,spT,pcT,hmac⟩ := assembleHmacObserved
    pre.stack avoid outside facts.machine.1.stringStride _ HkdfRows.ExpandFromPrk.Pack.layout_runRows_registered.restrict
    running saved sp ip words
  have paired := stackBlockPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor _ packingRows packingStack start.1
    (trace.mono (fun _ h => stackByte v facts.call pre.stack (by decide) (by decide) h))
    (depth := 376) sp (by decide) (by decide) start.2
  have pathU := start.1.trans pack
  have repState : Covered v (digestTick+24) u := ⟨pathU,paired⟩
  have repeated := CopyRepeat.copyPhasePrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor .words (releasePC := 0x200013e1) ⟨_,rfl,rfl,rfl,rfl⟩ (repState.atPC rep.rip) pathU rep.rip
    (count := 10) (BitVec.eq_of_toNat_eq count) (fun _ => packLoop rd loaded rep count)
    (boundary_ne_program outside (inProgram_of_textOffset 0x13e1 (by decide)))
    (boundary_ne_program outside (inProgram_of_textOffset 0x13e4 (by decide))) (by
      intro j hj
      change j < 80 at hj
      apply ScalarStore.watchFootprint facts.footprint cursor (keyResidentAtCall .expand v facts.reached facts.endpoint facts.call facts.footprint)
      · have low := rep.srcLow
        rw [count] at low
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [input]
        exact stackBytesInside .expand v facts.call pre.stack (offset := 272) (bytes := 80) (by decide) (by decide) ⟨j,hj,rfl⟩)
    (by
      intro j hj
      rw [dst]
      exact stackBytesInsideEntry (im := .hkdf) .expand v pre.stack (offset := 128) (bytes := 80) (by decide) (by decide) ⟨j,hj,rfl⟩)
  obtain ⟨q,c,prepare,noStores,callPC,slot,write,one,body⟩ := enterBodyObserved pre.stack avoid outside _
    ExpandLoad.registered.restrict runT argsT spT pcT hmac
  have ten := repeated.paired
  rw [show max 10 1 = 10 by decide] at ten
  have pathT : Advances (returnBoundary initial) (digestTick+24+10) initial t := pathU.trans iterations
  have atArgs := stackBlockPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor _ argumentsRows argumentsStack pathT (noStores.mono (fun _ h => h.elim))
    (depth := 376) spT (by decide) (by decide) ten
  have pathQ := pathT.trans prepare
  have callState : Covered v (digestTick+24+10+5) q := ⟨pathQ,atArgs⟩
  have reachedBody : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after bodyTick 0x2000f250 GuardOp.live := by
    apply RegisterEffect.AtPC.advance cursor (callState.atPC callPC)
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathQ)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor cursor
    obtain ⟨t,q,u,owned,ready,held,_⟩ := StackPush.reached (w := .expand) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint cursor here
      (show StackPush.Registered HkdfBody.table 0x200013fc 0x2000f250 (.imm 0x20001401) from StackPush.register rfl rfl rfl)
      (cur.fullCPU.rip.symm.trans callPC) (atArgs.2 here) ⟨write.low,write.mem,write.tables⟩
      (fun _ h => stackBytesInsideEntry (im := .hkdf) .expand v pre.stack (offset := 384) (bytes := 8) (by decide) (by decide) (by rw [slot] at h; exact h)) i
    exact ⟨t,q,u,owned,ready,held.rip⟩
  exact ⟨c,⟨pathQ.trans one,reachedBody.paired⟩,body⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
