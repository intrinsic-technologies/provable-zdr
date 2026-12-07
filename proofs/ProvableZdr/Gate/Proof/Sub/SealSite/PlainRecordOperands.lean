import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSavedIssue
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Proof.Pid1Prov.Sleep

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Pid1Prov Sub.Kept

private theorem top_at {h : List Edge} {f : CallFrame} {a : Nat}
    (head : (callStack h).head? = some f) (caller : [a] <+: callSites h) : f.edge.before.RIP.toNat = a := by
  obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨tail,hit⟩ := caller
  rw [callSites,eq] at hit
  exact (List.cons.inj hit).1.symm

/-- A marker read and the discard arm both point at the same stack scratch.
Only their requested lengths differ. -/
theorem scratchReadOperands {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : [0x4038d7] <+: callSites h ∨ [0x403954] <+: callSites h) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg2 = 0x447bb0 ∧
      (Engine.syscallArguments (ThreadContext.capture s)).arg3.toNat ≤ 1024 := by
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine sel pc
  obtain ⟨_,_,prior,before,on⟩ := atTopCaller inv src head
  have vis := Control.activeContext on.1 on.2
  rcases caller with marker | discard
  · have site := top_at head marker
    have local_ := statusLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [site]; decide)
    have sp := SlotCalls.callerRspAt inv src head site (show Sub.Pid1Stack.rspIn 0x4038d7 = (0x4479d0,0x4479d0) by decide)
    rw [site] at ptr len
    change _ = f.edge.before.regValue .r13 at ptr
    change f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 at local_
    exact ⟨by rw [ptr,local_,sp]; rfl, by rw [len]; change 1 ≤ 1024; decide⟩
  · have site := top_at head discard
    have local_ := discardLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [site]; decide)
    have sp := SlotCalls.callerRspAt inv src head site (show Sub.Pid1Stack.rspIn 0x403954 = (0x4479d0,0x4479d0) by decide)
    rw [site] at ptr len
    change _ = f.edge.before.regValue .r13 at ptr
    change f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 at local_
    exact ⟨by rw [ptr,local_,sp]; rfl, by rw [len]; change 1024 ≤ 1024; decide⟩

theorem childWaitOperand {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400270) (caller : [0x403895] <+: callSites h) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg2 = 0x447bb0 := by
  obtain ⟨f,head,_,ptr⟩ := waitStatus_of_table inv src.extra.transfers src.prefixMachine sel pc
  have site := top_at head caller
  have sp := SlotCalls.callerRspAt inv src head site (show Sub.Pid1Stack.rspIn 0x403895 = (0x4479d0,0x4479d0) by decide)
  rw [ptr,site,sp]; rfl

theorem childSleepRemainder {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400349) (caller : [0x403849] <+: callSites h) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg4 = 0 := by
  obtain ⟨f,head,⟨other,_,_⟩ | ⟨_,null⟩⟩ := sleepMode_of_table inv src.extra.transfers src.prefixMachine sel pc
  · have eq := top_at head caller
    rw [other] at eq; contradiction
  · exact null

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
