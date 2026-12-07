import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteFd
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameTag
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryLoop

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept

private theorem single_anchor {r : Row} {a : Nat} (anchors : r.anchors = [.at a]) (returns : r.returns = [])
    {pre : List Edge} {e : Edge} (anchored : r.Anchored pre e) : e.before.RIP.toNat = a := by
  rcases anchored with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
  · obtain rfl := List.mem_singleton.mp (anchors ▸ mem)
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

/-- From the most recent creating open to the LOAD success jump. An EINTR
retry starts a new suffix at the same CALL. -/
private def createRow : Row where
  anchors := [.at 0x400fdc]
  live := [⟨0x4003b0,0x4003c8,[0x400fdc]⟩,⟨0x400fe1,0x401000,[]⟩]
  bytes := [(0x451060,0x451080),(0x4510a0,0x4510b0),(0x5510d8,0x5510dc)]

set_option maxRecDepth 65536 in
private theorem create_closed : createRow.closed = true := by decide +kernel

private theorem open_number {h s} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carried : Coverage.Carries task.phase entry)
    {p : Span} (member : p ∈ createRow.live) (here : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    (Engine.syscallNumber entry.context).toNat = 2 := by
  have census : createRow.live.all (fun span => Coverage.syscallRows.all (fun row =>
      !span.has row.1 || decide (row.2 = 2))) = true := by decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp census _ member) _ (PhaseSrc.saved_row mi found carried)
  rw [Bool.or_eq_true] at ok
  rcases ok with off | isOpen
  · exact (PhaseSrc.not_has (by simpa only [Bool.not_eq_true'] using off) here.1 here.2.1).elim
  · exact of_decide_eq_true isOpen

private theorem create_calls (p : Span) (member : p ∈ createRow.live) : CallMisses createRow p where
  pending := fun _ parts call on => by
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
    simp [AvoidRel.SyscallWriteDisjoint, open_number parts.machine found (.inl ph) member on]
  blocked := fun _ parts t en wt found ph on => parts.stop.pid1_blocked_write_disjoint found ph (by
    simp [AvoidRel.SyscallWriteDisjoint, open_number parts.machine found (.inr (.inl ⟨wt,ph⟩)) member on])
  crypto := fun _ _ call on => (PhaseSrc.crypto_off
    (List.all_eq_true.mp (show createRow.live.all PhaseSrc.noCrypto = true by decide +kernel) p member) call on).elim

/-- The keys, wrapping key, and four-byte chunk index at the LOAD success
jump are exactly the bytes before the successful open was issued. -/
theorem create_origin_run {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x400fdc ∧ (∃ i, e.decision = .run i) ∧
      ∀ a, ((0x451060 ≤ a ∧ a < 0x451080) ∨ (0x4510a0 ≤ a ∧ a < 0x4510b0) ∨
        (0x5510d8 ≤ a ∧ a < 0x5510dc)) → Control.gateByte s a = Control.gateByte e.before a := by
  obtain ⟨pre,e,v,tail,i,cut,old,dec,active,anchor,_,bytes,_⟩ := Row.holds_of_parts createRow create_closed
    (by simp [createRow]) create_calls (by simp [createRow]) inv (parts_of_src src) (past_of_src src) _ (here_capture sel)
    ⟨⟨0x400fe1,0x401000,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  have ip : e.before.RIP = 0x400fdc := BitVec.eq_of_toNat_eq (single_anchor rfl rfl anchor)
  have sp := KfSigkill.rsp_main (parts_of_src (src_prefix src cut)) active (congrArg BitVec.toNat ip) (by decide +kernel)
  have reg : e.before.regValue .rsp = 0x44bfa0 := BitVec.eq_of_toNat_eq sp
  refine ⟨pre,e,tail,v,cut,old,active,ip,⟨i,dec⟩,?_⟩
  intro a bound
  have within : createRow.Q a := by
    rcases bound with b | b | b
    · exact ⟨(0x451060,0x451080),by decide,b⟩
    · exact ⟨(0x4510a0,0x4510b0),by decide,b⟩
    · exact ⟨(0x5510d8,0x5510dc),by decide,b⟩
  refine (bytes a within).trans ((WriteCensus.W400980P2.write400fdc old active ip
    (PhaseSrc.anchor_step inv cut dec)).1 a ?_)
  rintro ⟨j,hj,eq⟩
  change a = (e.before.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat at eq
  rw [reg,BitVec.toNat_add,BitVec.toNat_ofNat] at eq
  change a = (0x44bf98 + j % 2^64) % 2^64 at eq
  omega

/-- The keys, wrapping key, and four-byte chunk index at the LOAD success
jump are exactly the bytes before the successful open was issued. -/
theorem create_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x400fdc ∧
      ∀ a, ((0x451060 ≤ a ∧ a < 0x451080) ∨ (0x4510a0 ≤ a ∧ a < 0x4510b0) ∨
        (0x5510d8 ≤ a ∧ a < 0x5510dc)) → Control.gateByte s a = Control.gateByte e.before a := by
  obtain ⟨pre,e,tail,v,cut,prior,on,ip,_,bytes⟩ := create_origin_run inv src sel pc
  exact ⟨pre,e,tail,v,cut,prior,on,ip,bytes⟩

private def stateRow : Row where
  anchors := [.at 0x400ff9]
  live := [.at 0x401000]
  bytes := [(0x5510e0,0x5510e1)]

/-- The selected LOAD success path stores state 2 immediately before the jump. -/
theorem create_state {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) : bytesAt s 0x5510e0 (octets [2]) := by
  obtain ⟨pre,e,_,tail,i,cut,old,dec,active,anchor,_,bytes,_⟩ := Row.holds_of_parts stateRow
    (by decide +kernel) (by simp [stateRow])
    (fun p mem => by obtain rfl := List.mem_singleton.mp mem; exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel))
    (by simp [stateRow]) inv (parts_of_src src) (past_of_src src) _ (here_capture sel)
    ⟨.at 0x401000,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  have ip : e.before.RIP = 0x400ff9 := BitVec.eq_of_toNat_eq (single_anchor (a := 0x400ff9) rfl rfl anchor)
  have run := PhaseSrc.anchor_step inv cut dec
  have row := (F400980P2.step400ff9 old active ip run).1
  have on : Control.selected e.after := ⟨row.current.trans active.1,row.task ▸ active.2⟩
  obtain ⟨_,after⟩ := Contracts.Reply.after_edge inv cut
  have word : memLoad e.after.external 0x5510e0 8 = 2 := (F400980P2.row400ff9.step old.endpoint.refined.machine active ip run).1.writes
  have stored := Receive.weights_bss_word_byte after.endpoint.refined.machine on 0x5510e0 (2#8) word 0 (by decide) (by decide) (by decide)
  exact Control.memory_byte ((bytes _ ⟨(0x5510e0,0x5510e1),by decide,by decide⟩).trans stored)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
