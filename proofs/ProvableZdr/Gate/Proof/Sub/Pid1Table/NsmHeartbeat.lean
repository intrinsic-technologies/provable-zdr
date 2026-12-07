import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmBootWord
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueBase
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmHeartbeat
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources
open KfSigkill KfSigkill.ConfigFd.Issue

private def bufferLive : List Span :=
  [⟨0x40059a,0x4005b4,[]⟩,⟨0x4000c0,0x4000d0,[0x4005ab]⟩]

private def countLive : List Span :=
  [⟨0x4005a5,0x4005ab,[]⟩,⟨0x4000c0,0x4000ce,[0x4005ab]⟩]

private def argumentLive : List Span :=
  [Span.at 0x4005ab,⟨0x4000c0,0x4000ce,[0x4005ab]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem bufferClosed : (regRow 0x400595 bufferLive [.r14]).closed = true := by decide +kernel
private theorem countClosed : (regRow 0x4005a0 countLive [.rdx]).closed = true := by decide +kernel
private theorem argumentClosed : (regRow 0x4005a8 argumentLive [.rsi]).closed = true := by decide +kernel

private theorem assignedAt {site live reg value} (closed : (regRow site live [reg]).closed = true)
    (written : ∀ {g t v i u es}, Invariant installed g t v → Parts g t →
      (∀ {pre x tail}, g = pre ++ x :: tail → Parts pre x.before) →
      Control.selected t → t.RIP.toNat = site → Engine.step P t (.run i) = .next u es →
      u.regValue reg = value) {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (here : Here s ctx) (pos : ∃ p ∈ live, onSpan h ctx p) : ctx.get reg = value := by
  obtain ⟨g,e,_,rest,i,cut,prior,dec,on,anch,regs,_⟩ :=
    Row.holds_of_regs _ closed (by simp [regRow]) rfl (by simp [regRow]) inv parts past _ here pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = site := Nat.le_antisymm hi lo
    have old {pre : List Edge} {x : Edge} {tail : List Edge} (sp : g = pre ++ x :: tail) : Parts pre x.before :=
      past (show h = pre ++ x :: (tail ++ e :: rest) by simp [cut,sp])
    exact (regs reg (List.mem_singleton_self _)).trans
      (written prior (past cut) old on ip (SessionRbxParts.anchor_step inv cut dec))
  · cases bad

private theorem bufferWritten {g t v i u es} (inv : Invariant installed g t v) (parts : Parts g t)
    (on : Control.selected t) (ip : t.RIP.toNat = 0x400595) (step : Engine.step P t (.run i) = .next u es) :
    u.regValue .r14 = 0x44bf87 := by
  have wr := (F400560.row400595.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) step).1.writes
  change u.regValue .r14 = t.regValue .rsp + 7 at wr
  rw [wr,fixedRsp parts on ip (value := 0x44bf80) (by decide +kernel)]
  rfl

private theorem savedRead {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x4000ce) (chain : [0x4005ab] <+: callSites h) :
    ctx.get .rsi = 0x44bf87 ∧ ctx.get .rdx = 1 := by
  have pos : onSpan h ctx ⟨0x4000c0,0x4000ce,[0x4005ab]⟩ :=
    ⟨by rw [ip]; decide,by rw [ip]; decide,chain⟩
  constructor
  · apply assignedAt argumentClosed _ inv parts past here ⟨_,by decide,pos⟩
    intro g t v i u es prior before earlier active pc run
    have move : u.regValue .rsi = t.regValue .r14 :=
      (F400560.row4005a8.step prior.endpoint.refined.machine active (BitVec.eq_of_toNat_eq pc) run).1.writes
    rw [move]
    exact assignedAt bufferClosed (fun inv parts _ => bufferWritten inv parts) prior before earlier
      (here_capture active) ⟨⟨0x40059a,0x4005b4,[]⟩,by decide,
        by change _ ≤ t.RIP.toNat; rw [pc]; decide,by change t.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  · apply assignedAt countClosed _ inv parts past here ⟨_,by decide,pos⟩
    intro g t v i u es prior _ _ active pc run
    exact (F400560.row4005a0.step prior.endpoint.refined.machine active (BitVec.eq_of_toNat_eq pc) run).1.writes

/-- The heartbeat saves its caller's R14 at RSP-8 and pops it on both return paths. -/
def saved : Row where
  anchors := [Span.at 0x400560]
  live := [⟨0x400562,0x4005e3,[]⟩,⟨0x400160,0x400170,[0x40057f]⟩,
    ⟨0x4000c0,0x4000d0,[0x4005ab]⟩,⟨0x400220,0x400234,[0x4005cb]⟩]
  bytes := [(0x44bf90,0x44bf98)]

private theorem savedClosed : saved.closed = true := by kept_closed saved

private theorem syscallCases : ∀ p ∈ saved.live, ∀ row ∈ Coverage.syscallRows,
    p.lo ≤ row.1 → row.1 ≤ p.hi →
      row.2 = 1 ∨ row.2 = 3 ∨ (row.2 = 0 ∧ row.1 = 0x4000ce ∧ [0x4005ab] <+: p.chain) := by
  decide +kernel

private theorem disjoint {h s w p} (member : p ∈ saved.live)
    (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    {task entry} (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    AvoidRel.SyscallWriteDisjoint saved.Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have cases := syscallCases p member _ (SessionRbxParts.saved_row parts.machine found carries) on.1 on.2.1
  dsimp only at cases
  rcases cases with num | num | ⟨num,ip,chain⟩
  · simp [AvoidRel.SyscallWriteDisjoint,num]
  · simp [AvoidRel.SyscallWriteDisjoint,num]
  · have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task,entry,found,carries,rfl⟩
    obtain ⟨addr,size⟩ := savedRead inv parts past here ip (chain.trans on.2.2)
    change (Engine.syscallArguments entry.context).arg2 = 0x44bf87 at addr
    change (Engine.syscallArguments entry.context).arg3 = 1 at size
    simp only [AvoidRel.SyscallWriteDisjoint,num,addr,size]
    refine ⟨by decide,?_⟩
    intro j hj q
    obtain ⟨b,mem,lo,_⟩ := q
    obtain rfl := List.mem_singleton.mp mem
    change j < 1 at hj
    change 0x44bf90 ≤ 0x44bf87 + j at lo
    omega

private theorem calls (p : Span) (member : p ∈ saved.live) : CallMissesP saved p where
  pending inv parts past call on := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact disjoint member inv parts past found (.inl phase) on
  blocked inv parts past task entry wait found phase on :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      (disjoint member inv parts past found (.inr (.inl ⟨wait,phase⟩)) on)
  crypto _ _ _ call on := by
    have checked : saved.live.all SessionRbxParts.noCrypto = true := by decide +kernel
    exact (SessionRbxParts.crypto_off (List.all_eq_true.mp checked p member) call on).elim

theorem savedHolds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : saved.Holds h s :=
  Row.holds_of_partsP _ savedClosed (by simp [saved]) calls (by simp [saved])
    inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp))

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmHeartbeat
