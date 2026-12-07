import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootRbxRows
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueBase
import ProvableZdr.Gate.Census.Rows.F400560

namespace ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs CallSetup
open Census Sub.Kept SessionRbxParts ConfigFd.Issue

private theorem register_at {a : Nat} {l : List Span} {r : X86.Syntax.Reg} {v : BitVec 64}
    (closed : (regRow a l [r]).closed = true)
    (write : ∀ {h s w i u es}, Invariant installed h s w → Parts h s → Past h →
      Control.selected s → s.RIP.toNat = a → Engine.step P s (.run i) = .next u es →
      u.regValue r = v)
    {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s) (past : Past h)
    (here : Here s ctx) (on : ∃ p ∈ l, onSpan h ctx p) : ctx.get r = v := by
  obtain ⟨pre,e,w0,tail,i,cut,prior,dec,sel,anchor,kept,_⟩ :=
    Row.holds_of_regs _ closed (by simp [regRow]) rfl (by simp [regRow]) inv parts past ctx here on
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at a := List.mem_singleton.mp mem
    exact (kept r (by simp [regRow])).trans (write prior (past cut) (past_prefix past cut)
      sel (Nat.le_antisymm hi lo) (anchor_step inv cut dec))
  · simp [regRow] at mem

private def wrapper : Span := ⟨0x4000c0,0x4000ce,[0x4005ab]⟩

private theorem bufferReg {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (loc : s.RIP.toNat = 0x4005a8) :
    s.regValue .r14 = 0x44bf87 := by
  apply register_at (a := 0x400595) (l := [⟨0x40059a,0x4005a8,[]⟩,
    ⟨0x4005ab,0x4005b4,[]⟩, ⟨0x4000c0,0x4000d0,[0x4005ab]⟩]) (r := .r14)
    (by decide +kernel) _ inv parts past (here_of sel)
    ⟨_,List.mem_cons_self,onPlain loc (by decide : 0x40059a ≤ 0x4005a8 ∧ 0x4005a8 ≤ 0x4005a8)⟩
  intro h t v i u es prior before _ active pc step
  have wr := (effectAt F400560.row400595 prior active step (BitVec.toNat_inj.mp pc)).writes
  change u.regValue .r14 = t.regValue .rsp + 7 at wr
  rw [wr, fixedRsp before active pc (value := 0x44bf80) (by decide +kernel)]
  rfl

theorem saved_operands {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (here : Here s ctx) (on : onSpan h ctx wrapper) :
    ctx.get .rsi = 0x44bf87 ∧ ctx.get .rdx = 1 := by
  constructor
  · apply register_at (a := 0x4005a8) (l := [Span.at 0x4005ab,wrapper]) (by decide +kernel)
      _ inv parts past here ⟨wrapper,by decide,on⟩
    intro h t v i u es prior before earlier sel pc step
    exact ((effectAt F400560.row4005a8 prior sel step (BitVec.toNat_inj.mp pc)).writes :
      u.regValue .rsi = t.regValue .r14).trans (bufferReg (s := t) prior before earlier sel pc)
  · apply register_at (a := 0x4005a0) (l := [⟨0x4005a5,0x4005ab,[]⟩,wrapper])
      (by decide +kernel) _ inv parts past here ⟨wrapper,by decide,on⟩
    intro h t v i u es prior before earlier sel pc step
    exact (effectAt F400560.row4005a0 prior sel step (BitVec.toNat_inj.mp pc)).writes

/-- Only the heartbeat read can copy to userspace while either boot callee holds RBX. -/
private theorem saved_bounds {h s w p task entry} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Past h) (found : s.external.task? pid1 = some task)
    (carry : Coverage.Carries task.phase entry) (mem : p ∈ savedRow.live)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    AvoidRel.SyscallWriteDisjoint savedRow.Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have classify : ∀ p ∈ savedRow.live, ∀ z ∈ Coverage.syscallRows, p.has z.1 = true →
      (z.2 = 0 ∧ z.1 = 0x4000ce ∧ p.chain = wrapper.chain) ∨
      z.2 = 1 ∨ z.2 = 3 ∨ z.2 = 41 ∨ z.2 = 42 := by decide +kernel
  have has : p.has (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by
    simp [Span.has,on.1,on.2.1]
  have casesAt := classify p mem _ (saved_row parts.machine found carry) has
  simp only [Prod.fst, Prod.snd] at casesAt
  rcases casesAt with ⟨n,pc,chain⟩ | n | n | n | n
  · have wrap : onSpan h (Pid1Prov.savedIssueContext entry) wrapper :=
      ⟨by rw [pc]; decide, by rw [pc]; decide,chain ▸ on.2.2⟩
    obtain ⟨buf,len⟩ := saved_operands inv parts past (.inr ⟨task,entry,found,carry,rfl⟩) wrap
    change (Engine.syscallArguments entry.context).arg2 = 0x44bf87 at buf
    change (Engine.syscallArguments entry.context).arg3 = 1 at len
    simp only [AvoidRel.SyscallWriteDisjoint,n,buf,len]
    constructor
    · decide
    · intro j lt q
      obtain ⟨b,mem,lo,_⟩ := q
      obtain rfl : b = (0x44bf88,0x44bf90) := List.mem_singleton.mp mem
      change 0x44bf88 ≤ 0x44bf87 + j at lo
      change j < 1 at lt
      omega
  all_goals simp [AvoidRel.SyscallWriteDisjoint,n]

theorem saved_calls (p : Span) (mem : p ∈ savedRow.live) : CallMissesP savedRow p where
  pending inv parts past call on := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact saved_bounds inv parts past found (.inl phase) mem on
  blocked inv parts past task entry wait found phase on :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      (saved_bounds inv parts past found (.inr (.inl ⟨wait,phase⟩)) mem on)
  crypto _ _ _ call on := (crypto_off (List.all_eq_true.mp
    (by decide +kernel : savedRow.live.all noCrypto = true) p mem) call on).elim

end ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
