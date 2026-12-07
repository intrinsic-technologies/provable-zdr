import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsCloseWindow
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop

/-! The actual successful close in a prefix has a pending PID-1 call and a measured caller. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites

/-- The guarded session-word callers, the cleanup truncate caller, and the two boot callers. -/
def closeCallers : List Nat :=
  [0x4004c7,0x4006a7,0x4006f7,0x4032ad,0x403409,0x4037d9,
   0x4037fd,0x403821,0x403a28,0x4008d6,0x400a6c,0x4005cb]

private theorem measured_close_calls : successors.all (fun r => match r.2 with
    | .call target _ => target != fnOf 0x400232 || decide (r.1 ∈ closeCallers)
    | _ => true) = true := by decide +kernel

theorem close_site_of_event {h s w d u es n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (close : ClosedSlot n ⟨s,d,u,es⟩) :
    ∃ ans, d = .reply ans ∧ ∃ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 3 ∧
      (Pid1Prov.savedIssueContext call.entry).RIP = 0x400232 ∧
      (((Pid1Prov.savedIssueContext call.entry).get .rdi).setWidth 32).toNat = n ∧
      ∃ p ∈ closeCallers, [p] <+: callSites h := by
  obtain ⟨c,seen,pid,nr,fd,_⟩ := close
  rcases Contracts.Attempt.call_cases seen with ⟨ans,dec,_⟩ | ⟨_,dec⟩
  · have reply := Contracts.Attempt.call_reply dec seen
    rw [pid] at reply
    obtain ⟨call,pending,num,args,_⟩ := reply
    have number := BitVec.eq_of_toNat_eq (y := (3 : BitVec 64)) (num.symm.trans nr)
    have row := (complete_row src.machine (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)) 0).1
    rw [number] at row
    have unique : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
    have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400232 := unique _ row rfl
    have here := here_pending call
    have hit : ReleasePC.reached (Pid1Prov.savedIssueContext call.entry).RIP.toNat = true := by rw [ip]; decide +kernel
    refine ⟨ans,dec,call,pending,number,BitVec.eq_of_toNat_eq ip,by rw [args] at fd; exact fd,?_⟩
    cases st : callStack h with
    | nil =>
      have atFn := (fnTop_of_parts inv (Pid1FdSources.parts_of_src src)
        (fun sp => Pid1FdSources.parts_of_src (src_at src sp))).top _ here hit
      rw [st,ip] at atFn
      exact absurd atFn (by change ¬ (fnOf 0x400232 ∈ rootFns); decide +kernel)
    | cons f tail =>
      have flow := top_frame_flow inv (Pid1FdSources.parts_of_src src)
        (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) here hit st
      rw [ip] at flow
      exact ⟨_,by simpa using List.all_eq_true.mp measured_close_calls _ flow,
        by unfold callSites; rw [st]; exact ⟨_,rfl⟩⟩
  · obtain ⟨_,task,entry,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [pid] at found
    exact ((fdCallsAt inv src).notBlocked _ _ _ found blocked (by rw [← num,nr]; decide)).elim

end ProvableZdr.Gate.Proof.Sub.Pid1Table
