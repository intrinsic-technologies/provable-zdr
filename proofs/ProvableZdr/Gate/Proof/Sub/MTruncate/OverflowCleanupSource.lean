import ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScanHistory
import ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowPipeSuffix
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Pid1OpenSites

/-- Descriptor accounting at the instruction that finishes either six-word scan. -/
def NoPipesAfterScan : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.run i) = .next u es → OverflowSeen h →
    OverflowScan.ScanExit ⟨s,.run i,u,es⟩ → NoGatePipes u

/-- On a descriptor reply, every call the observer records is PID 1's. -/
private theorem fdReply_pid1 {s d u es got c} (desc : fdReply ⟨s,d,u,es⟩ = some got)
    (call : (Edge.mk s d u es).call = some c) : c.tid = pid1 := by
  cases d with
  | reply a =>
    simp only [fdReply] at desc
    split at desc
    · rename_i cur
      obtain ⟨ref, _, _⟩ := Contracts.Attempt.call_reply rfl call
      exact Option.some.inj ((pendingSyscall_lookup ref).1.symm.trans cur)
    · contradiction
  | _ => contradiction

/-- Once an overflowing request has released its last pipe, no later edge of
the accepted history gives PID 1 another pipe. -/
private theorem keep_noPipes {h s w d u es w'}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w')
    (run : Engine.step P s d = .next u es) (seen : OverflowSeen h) (empty : NoGatePipes s) :
    NoGatePipes u := by
  by_cases reply : (∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a
  · cases fd : fdReply ⟨s,d,u,es⟩ with
    | none =>
      exact QuietPid1.noGatePipes_of_fdsEq src.machine
        (KernelFrame.pid1Fds_frame_at inv src.machine
          (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv src.prefixMachine) run reply
          (noPid1FdCompletion_of_fdReply src.machine fd)) empty
    | some got =>
      apply QuietRest.replies_of_history inv src.machine src.prefixMachine run reply _ empty
      intro c call
      have who := fdReply_pid1 fd call
      exact ⟨who, noReturnedPipe2_after_overflow next seen _ List.mem_cons_self c call who⟩
  · exact QuietRest.noGatePipes_step src.machine run reply empty

private theorem noPipes_of_scanned (scan : NoPipesAfterScan)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : OverflowScan.Scanned h) : NoGatePipes s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot b loaded =>
    obtain ⟨pre,x,tail,split,_⟩ := cut
    simp at split
  | @snoc hist t d u es _ run ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v, arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist t v := by simpa [e] using arch
    have src0 := Kept.src_prefix src (pre := hist) (e := e) (tail := []) rfl
    obtain ⟨pre,x,tail,split,over,exited⟩ := cut
    rcases List.eq_nil_or_concat tail with rfl | ⟨mid,last,rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
      obtain ⟨i,dec⟩ := exited.1
      change d = .run i at dec
      subst d
      exact scan prior src0 run over exited
    · have split' : hist ++ [e] = (pre ++ x :: mid) ++ [last] := by
        simpa [List.concat_eq_append, List.append_assoc, e] using split
      have short := (List.append_singleton_inj.mp split').1
      obtain ⟨clock, mem, bad⟩ := over
      have seen : OverflowSeen hist := ⟨clock, short ▸ List.mem_append_left _ mem, bad⟩
      exact keep_noPipes prior src0 inv run seen
        (ih prior src0 ⟨pre,x,mid,short,⟨clock,mem,bad⟩,exited⟩)

/-- Source-state supplier for the extra invariant. Both truncate callers and
gate_stop use the same scan cut and the same descriptor suffix. -/
theorem cleanupEntryNoPipes_of_scan_history (scan : NoPipesAfterScan) :
    QuietPid1.CleanupEntryNoPipes := by
  intro h s w i u es inv src sel run seen _ _ selU pc
  exact noPipes_of_scanned scan inv src (OverflowScan.scanned_before_cleanup inv src sel run seen selU pc)

end ProvableZdr.Gate.Proof.Sub.MTruncate
