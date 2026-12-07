import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadCall

import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRepAttempt

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Entries Sub.Kept

/-- The two ranges observed by the record refinement. The request-body scrub
fits between these ranges, and the wire output begins just after both. -/
def recordAddress (a : Nat) : Prop :=
  (0x451040 ≤ a ∧ a < 0x4510c0) ∨ (0x5510d0 ≤ a ∧ a < 0x5510e1)

theorem record_keep {s u : KernelState} {rx phase ready n}
    (keep : ∀ {a b}, (∀ j < b.size, recordAddress (a+j)) → bytesAt s a b → bytesAt u a b)
    (old : RecordMemory s rx phase ready n) : RecordMemory u rx phase ready n := by
  have tag (k : UInt8) : bytesAt s 0x5510e0 (octets [k]) → bytesAt u 0x5510e0 (octets [k]) := by
    refine keep fun j lt => Or.inr ?_
    change j < 1 at lt
    omega
  have keys (k : Keys) (old : keysAt s k) : keysAt u k := by
    obtain ⟨req, rep, getReq, getRep⟩ := old
    exact ⟨req,rep,keep (fun j lt => .inl (by omega)) getReq,
      keep (fun j lt => .inl (by omega)) getRep⟩
  cases phase <;> try exact old
  case attest =>
    exact ⟨tag _ old.1, old.2⟩
  case load k =>
    obtain ⟨st,derived,size,scalar,cursor⟩ := old
    exact ⟨tag _ st,derived,size,keep (fun j lt => .inl (by omega)) scalar,cursor⟩
  case weights kw k j =>
    obtain ⟨st,load,atKeys,word,size,lt,index,cursor⟩ := old
    exact ⟨tag _ st,load,keys k atKeys,keep (fun j lt => .inl (by omega)) word,size,lt,
      keep (fun n bound => .inr (by rw [Receive.littleBytes4_size] at bound; omega)) index,cursor⟩
  case ready k j =>
    obtain ⟨st,has,atKeys,index,rest⟩ := old
    exact ⟨tag _ st,has,keys k atKeys,
      keep (fun n bound => .inr (by rw [Crypto.littleBytes_size] at bound; omega)) index,rest⟩

private theorem send_record_keep {s u : KernelState} {rx f next w}
    (keep : ∀ {a b}, (∀ j < b.size, recordAddress (a+j)) → bytesAt s a b → bytesAt u a b)
    (old : SendRecord s rx f next w) : SendRecord u rx f next w := by
  cases next <;> simp only [SendRecord] at old ⊢ <;> try first | trivial | exact record_keep keep old
  case paused =>
    intro rep
    exact ⟨keep (fun n bound => .inr (by rw [Crypto.littleBytes_size] at bound; omega)) (old rep).1,
      (old rep).2⟩
  by_cases rep : f.kind = 0x82 <;> simp only [rep, ite_true, ite_false] at old ⊢
  · exact ⟨record_keep keep old.1,old.2⟩
  · exact record_keep keep old

private theorem after_push {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (jump : relativeBranchAt s.RIP.toNat = some 0x400160) (rsp : s.regValue .rsp = 0x44bfa0)
    {rx f next w0} (old : SendRecord s rx f next w0) : SendRecord u rx f next w0 := by
  apply send_record_keep _ old
  intro a b range data
  by_cases empty : b.size = 0
  · obtain ⟨scalar, size, before⟩ := scalar_bytes inv src
    have after := bytes_after_main_call inv src sel run direct jump rsp (by decide) before
    have pos : 0 < scalar.size := by omega
    have byte := Contracts.Wire.gateByte_of_bytesAt after ⟨0,pos⟩
    exact ReadParts.bytesAt_keep data ⟨_, by rw [byte]; rfl⟩ (fun j lt => by omega)
  · have r := range 0 (Nat.pos_of_ne_zero empty)
    simp only [recordAddress,Nat.add_zero] at r
    exact bytes_after_main_call inv src sel run direct jump rsp (by omega) data

/-- The issuing write CALL preserves its encoded frame and the appropriate
record layout. A REP additionally records the open attempt at byte zero. -/
theorem write_call_of_attempt {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat ∈ ReleasePC.frameWrites)
    (attempt : s.RIP.toNat = ReleasePC.replyWrite → ∃ j q, (monAt installed h).active = some j ∧
      (monAt installed h).attempts[j]? = some q ∧ q.emittedReply = none) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have ⟨direct, jump, range⟩ := (show ∀ n ∈ ReleasePC.frameWrites, gateCallLength n = some 5 ∧
    relativeBranchAt n = some 0x400160 ∧ Sub.Pid1Stack.rspRange n = some (0x44bfa0,0x44bfa0) by
    decide +kernel) _ pc
  have bounds := (src.extra.pid1Frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1
    0x44bfa0 0x44bfa0 range
  have rsp : s.regValue .rsp = 0x44bfa0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm bounds.2 bounds.1)
  obtain ⟨empty, on, rip, _, _, regs, _, _⟩ :=
    Receive.direct_call_with_slot inv.endpoint.refined.machine sel direct jump step
  obtain ⟨ch,f,next,b,j,prepared⟩ := (inv.endpoint.refined.wire hist).prepared sel pc
  have owner := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩)
    (enterSite_none_of_quiet (show quietPC u.RIP.toNat = true by rw [rip]; decide))
  have held : WriteWrapperCut installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
    apply writeWrapper_of_call (e := ⟨s,.run i,u,es⟩) sel ⟨_,rfl⟩ pc prepared (by rw [rip]; decide) owner
    · intro r mem; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact regs 7 (by decide)
      · exact regs 6 (by decide)
      · exact regs 2 (by decide)
    · exact KfSigkill.ConfigFd.live_run (parts_of_src src) prepared.fd step
    · exact bytes_after_main_call inv src sel step direct jump rsp (by decide) prepared.source
    · exact after_push inv src sel step direct jump rsp prepared.record
    · exact quiet.2.2.2.2
    · exact quiet.2.2.1
    · exact empty
    · intro kind
      apply attempt
      have check := prepared.kindAtCall pc
      rw [kind] at check
      exact (show ∀ n ∈ ReleasePC.frameWrites, writeKind n = some 0x82 → n = ReleasePC.replyWrite
        by decide) _ pc check
  refine at_wrapper inv hist on quiet (by rw [rip]; decide) ?_ held ?_
  · intro _ _ cut; rw [rip] at cut; exact absurd cut (by decide)
  · obtain ⟨b,size,old⟩ := scalar_bytes inv src
    have now := bytes_after_main_call inv src sel step direct jump rsp (by decide) old
    simpa only [bytesAt,size] using now.trans old.symm

theorem write_call {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat ∈ ReleasePC.frameWrites) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply write_call_of_attempt inv src hist sel step quiet pc
  intro rep
  obtain ⟨_,f,_,_,_,prepared⟩ := (inv.endpoint.refined.wire hist).prepared sel pc
  have kind := prepared.kindAtCall pc
  rw [rep] at kind
  have repKind : f.kind = 0x82 := (Option.some.inj kind).symm
  exact ReplyAttempt.fresh_reply inv.endpoint.monitor prepared.phase repKind prepared.fresh.2

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
