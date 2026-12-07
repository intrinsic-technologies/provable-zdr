import ProvableZdr.Gate.Proof.Pid1Prov.RepCallArguments
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Sub.Kept.LibRowsSrc
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Launch Sub.Kept CryptoBridge

inductive MemsetCaller where
  | session | preparation | attest | weights | scratch

def MemsetCaller.pc : MemsetCaller → BitVec 64
  | .session => 0x402bfc | .preparation => 0x402c62 | .attest => 0x402d90
  | .weights => 0x40313f | .scratch => 0x40390a

def MemsetCaller.dest : MemsetCaller → Nat
  | .session => 0x5510f5 | .weights => 0x447bd4 | _ => 0x447bb0

def MemsetCaller.count : MemsetCaller → Nat
  | .session => 0x361d | .preparation => 0x3fe | .attest => 0xa0 | .weights => 0xdc | .scratch => 0x400

private theorem MemsetCaller.inputs (c : MemsetCaller) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (pc : s.RIP = c.pc) :
    s.regValue .rdi = BitVec.ofNat 64 c.dest ∧ s.regValue .rdx = BitVec.ofNat 64 c.count := by
  cases c with
  | session =>
    refine ⟨?_, args402bfc inv src active pc⟩
    exact LibStores.setRdi_atS inv src (here_capture active) ⟨⟨0x402bf5,0x402bfc,[]⟩,
      by simp [LibStores.setRdiRow], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  | preparation => exact args402c62 inv src active pc
  | attest => exact args402d90 inv src active pc
  | weights => exact args40313f inv src active pc
  | scratch =>
    exact (privconst% ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
      ProvableZdr.Gate.Proof.Pid1Prov.clearScratchInputs) inv src active pc
      (phaseRsp_eq inv.endpoint.refined.machine active pc (by decide))

private def SetState (c : MemsetCaller) (s : KernelState) : Prop :=
  Solo pid1 s ∧ MemsetStage c.dest c.count s ∧
    (∃ bx r12 r13 r14 r15, MemsetCalleeRegs s bx r12 r13 r14 r15) ∧ SlotWord s (c.pc + 6)

private theorem enterSetState (c : MemsetCaller) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = c.pc)
    (step : Engine.step P s (.run i) = .next u es) : SetState c u := by
  have sp := phaseRsp_eq inv.endpoint.refined.machine sel pc (by cases c <;> decide)
  have spec : StepSpec c.pc (.ord (.callPush 6) (.callIndirect 0x4066d0)) := by
    cases c
    · exact F4011a0P06.step402bfc
    · exact F4011a0P06.step402c62
    · exact F4011a0P06.step402d90
    · exact F4011a0P07.step40313f
    · exact F4011a0P10.step40390a
  obtain ⟨tables,entry,stack,pushed,regs,_⟩ := AttestEnc.gate_call_rip_mem spec inv sel pc
    (by cases c <;> decide +kernel) step (by rw [sp]; decide)
  have slot : SlotWord u (c.pc + 6) := SlotWord.of_memLoad inv.endpoint.refined.machine sel tables (by rwa [sp] at pushed)
  obtain ⟨dest,count⟩ := c.inputs inv src sel pc
  have solo := dispatcher_solo inv.endpoint sel (by rw [pc]; cases c <;> decide)
  refine ⟨solo.of_tables tables, .at0 entry ?_ ?_, ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,?_⟩, slot⟩
  · rw [regs .rdi (by decide), dest]; cases c <;> rfl
  · rw [regs .rdx (by decide), count]; cases c <;> rfl
  · rw [stack, sp]; decide

private theorem stepSetState (c : MemsetCaller) {h w} {e : Edge}
    (inv : Invariant installed h e.before w) (state : SetState c e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ SetState c e.after) ∨ stackChange e = .pop := by
  obtain ⟨solo,st,⟨_,_,_,_,_,regs⟩,slot⟩ := state
  by_cases own : ∃ i, e.decision = .run i
  · obtain ⟨i,dec⟩ := own
    rw [dec] at step
    have safe : c.dest + c.count < 2^64 := by cases c <;> decide
    have disjoint (j : Nat) (small : j < 8) : 0x4479c8 + j < c.dest ∨ c.dest + c.count ≤ 0x4479c8 + j := by
      left; cases c <;> simp only [MemsetCaller.dest] <;> omega
    rcases memset_run_step inv solo safe disjoint st regs slot step with
      ⟨live,next,saved,word,kept,_⟩ | ⟨_,_,_,_,_,_,_,_,_,pop,_⟩
    · refine .inl ⟨?_,live,next,⟨_,_,_,_,_,saved⟩,word⟩
      cases e; simp_all only
    · apply Or.inr
      cases e; simp_all only
  · obtain view | impossible := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have byte (a : Nat) : Control.gateByte e.after a = Control.gateByte e.before a := by
        simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),view.solo solo,st.of_sameProcessView view,
        ⟨_,_,_,_,_,regs.of_sameProcessView view⟩,fun j small => (byte _).trans (slot j small)⟩
    · exact impossible.elim

private theorem setStateAtHead (c : MemsetCaller) {h s w f} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (head : (callStack h)[0]? = some f) (caller : f.edge.before.RIP = c.pc) : SetState c s := by
  cases stack : callStack h with
  | nil => rw [stack] at head; cases head
  | cons g older =>
    rw [stack,List.getElem?_cons_zero,Option.some.injEq] at head
    subst g
    obtain ⟨pre,body,split,_,_,interval⟩ := callStack_interval (above := []) stack
    obtain ⟨v,archived⟩ := inv.prefix pre.length f.edge (by simp [split])
    have prior : Invariant installed pre f.edge.before v := by simpa [split] using archived
    obtain ⟨_,i,dec,active,_,_⟩ := callStack_origin (show f ∈ callStack h from stack ▸ List.mem_cons_self)
    have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
    obtain ⟨step,path⟩ := last_segment full.reached
    rw [dec] at step
    have born := enterSetState c prior (src_prefix src split) active caller step
    have hist : Invariant installed ((pre ++ [f.edge]) ++ body) s w := by
      simpa only [List.append_assoc,List.singleton_append] using full
    exact (field_in_leaf_frame (SetState c) (fun prior => stepSetState c prior) born interval path hist).2

private theorem setWindow {c : MemsetCaller} {s : KernelState} (p : Receive.WeightsMemsetRep)
    (stage : MemsetStage c.dest c.count s) (pc : s.RIP = p.pc) :
    c.dest ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + p.width * (s.regValue .rcx).toNat ≤ c.dest + c.count := by
  cases p <;> simp only [Receive.WeightsMemsetRep.pc,Receive.WeightsMemsetRep.width,Nat.one_mul] at pc ⊢ <;>
    cases stage <;> simp_all <;> omega

/-- The bound at each of the three REP instructions for all five live callers. -/
theorem memsetInvocationExtent (c : MemsetCaller) {h s w f} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (head : (callStack h)[0]? = some f) (caller : f.edge.before.RIP = c.pc)
    (p : Receive.WeightsMemsetRep) (pc : s.RIP = p.pc) :
    c.dest ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + p.width * (s.regValue .rcx).toNat ≤ c.dest + c.count :=
  setWindow p (setStateAtHead c inv src head caller).2.1 pc

/-- The same bound on an edge entering a REP instruction, using the source archive. -/
theorem memsetInvocationExtentAfter (c : MemsetCaller) {h s w f i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (head : (callStack h)[0]? = some f) (caller : f.edge.before.RIP = c.pc)
    (keep : gateKeepsFrames s.RIP.toNat = true) (run : Engine.step P s (.run i) = .next u es)
    (p : Receive.WeightsMemsetRep) (pc : u.RIP = p.pc) :
    c.dest ≤ (u.regValue .rdi).toNat ∧ (u.regValue .rdi).toNat + p.width * (u.regValue .rcx).toNat ≤ c.dest + c.count := by
  rcases stepSetState (e := ⟨s,.run i,u,es⟩) c inv (setStateAtHead c inv src head caller) run with ⟨_,target⟩ | pop
  · exact setWindow p target.2.1 pc
  · rw [stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) keep] at pop
    cases pop

end ProvableZdr.Gate.Proof.Pid1Prov
