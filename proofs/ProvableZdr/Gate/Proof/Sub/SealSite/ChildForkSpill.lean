import ProvableZdr.Gate.Proof.Sub.Kept.ConfigRows
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Census.Prov.WordMemory

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine LinuxUserProofs X86Proofs
open Sub.Kept CallSetup Census Census.Prov Contracts.Reply KfSigkill.SessionRbxParts

/-- The saved clock entry has the buffer of its issuing instruction. Only the machine
invariant at each earlier source is needed for the backwards walk to the wrapper caller. -/
private theorem clockAddress {h s w entry} (inv : Invariant installed h s w) (past : Past h)
    (saved : SavedEntry s entry) (ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400328) :
    (Engine.syscallArguments entry.context).arg2.toNat = 0x447bb0 := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached saved
  obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using arch
  obtain ⟨_,seen,_⟩ := span.issuedSaved prior (past span.split).machine
  obtain ⟨i,run,on,_⟩ := parentInstruction_source seen
  rcases Census.pid1_run_row_or_syscall prior on (run ▸ span.step) with row | ⟨task,actual,found,ph,issued⟩
  · obtain ⟨t,hit,phase⟩ := span.after
    exact (span.before ⟨t,row.task ▸ hit,phase⟩).elim
  · obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := span.after
    all_goals obtain rfl := Option.some.inj (hit.symm.trans found)
    · cases Task.Phase.syscall.inj (pending.symm.trans ph)
      have pc : e.before.RIP = 0x400328 := by
        change (entry.returnPoint.rip - 2).toNat = 0x400328 at ip
        rw [issued.ret] at ip
        change (e.before.RIP + 2 - 2).toNat = _ at ip
        rw [BitVec.add_sub_cancel] at ip
        exact BitVec.eq_of_toNat_eq ip
      have earlier : ∀ x ∈ pre, MachineInv x.before := by
        intro x member
        obtain ⟨front,rest,cut⟩ := List.append_of_mem member
        exact (past (pre := front) (x := x) (tail := rest ++ e :: tail) (by simp [span.split,cut])).machine
      rw [issued.arguments]
      exact (Pid1Prov.clockBuffer_of_table prior (Sub.MTruncate.priorTransfers_of_machines prior earlier)
        earlier on pc).1
    · rw [ph] at blocked; contradiction

private theorem spillCalls (p : Span) (mem : p ∈ spillRow.live) : CallMissesP spillRow p := by
  have which {s : KernelState} {h t entry} (mi : MachineInv s)
      (found : s.external.task? pid1 = some t) (carries : Coverage.Carries t.phase entry)
      (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
      (Engine.syscallNumber entry.context).toNat = 57 ∨
      (Engine.syscallNumber entry.context).toNat = 228 ∧ (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400328 := by
    have table : ∀ r ∈ Coverage.syscallRows, ∀ q ∈ spillRow.live, q.lo ≤ r.1 → r.1 ≤ q.hi →
        r.2 = 57 ∨ r.2 = 228 ∧ r.1 = 0x400328 := by decide +kernel
    exact table _ (saved_row mi found carries) p mem on.1 on.2.1
  constructor
  · intro h s w inv parts past call on
    obtain ⟨t,found,phase⟩ := pendingSyscall_lookup call
    rcases which parts.machine found (.inl phase) on with fork | ⟨clock,addr⟩
    · simp only [AvoidRel.SyscallWriteDisjoint, fork]
      exact fun all => (by simp [Row.Q,spillRow] : ¬ spillRow.Q 0) (all 0)
    · simp only [AvoidRel.SyscallWriteDisjoint, clock]
      have buffer := clockAddress inv past ⟨_,found,.inl phase⟩ addr
      intro j small byte
      obtain ⟨range,member,lo,hi⟩ := byte
      obtain rfl : range = (0x447a98,0x447aa0) := List.mem_singleton.mp member
      change (Engine.syscallArguments call.entry.context).arg2.toNat + j < 0x447aa0 at hi
      omega
  · intro h s w inv parts past t entry wait found phase on
    have numbers := parts.stop.pid1_blocked_number found phase
    rcases which parts.machine found (.inr (.inl ⟨wait,phase⟩)) on with fork | ⟨clock,_⟩
    all_goals
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at numbers
      rcases numbers with n | n | n | n | n | n | n
      all_goals simp_all
  · intro h w im e ret inv parts past call on
    exact (crypto_off ((by decide +kernel : ∀ q ∈ spillRow.live, noCrypto q = true) p mem) call on).elim

/-- The CONFIG spill at the live fork SYSCALL, from the history induction's current source. -/
theorem forkSpill : Sub.ChildExecPath.ForkWordSrc 0x447a98 0x44e008 := by
  intro h s w inv src sel pc
  have site : ∃ p ∈ spillRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400200, 0x400214, []⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anch,_,bytes,_⟩ :=
    Row.holds_srcP spillRow spillRow_closed (by simp [spillRow]) spillCalls (by simp [spillRow])
      inv src _ (here_capture sel) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,empty,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have anchor : e.before.RIP = 0x4036ab := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have keep := (WriteCensus.W4011a0P09.write4036ab prior on anchor (anchor_step inv cut dec)).1
    have earlier := src_prefix src cut
    have word := (Pid1Prov.configWords_at_read_of_table prior earlier
      (Pid1Prov.preparationHistory_of_source prior earlier) on anchor).1
    have old : WordAt e.before 0x447a98 0x44e008 := WordAt.of_bss_load (addr := 0x447a98) (val := 0x44e008)
      prior.endpoint.refined.machine on rfl (by decide) (by decide) word
    refine ⟨old.1,old.2.1,fun j small => ?_⟩
    rw [bytes _ ⟨(0x447a98,0x447aa0), by simp [spillRow], by dsimp; omega,
        by change j < 8 at small; dsimp; omega⟩,
      keep _ (by simp [WriteCensus.WriteKind.MayWrite]),old.2.2 j small]
  · cases empty

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
