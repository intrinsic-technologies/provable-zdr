import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputState

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86
open Sub.Kept Pid1OpenSites.Launch

/-- Finish, park, or retain a saved output read with the same memory and monitor observation. -/
theorem drainState_carried_of_readPipe (source : ReachedSource) (returns : CallReturns) (silence : PostForkSilent)
    (outputPipe : ReadPipeAt true) {h s w d u es task en w'}
    (inv : Invariant installed h s w) (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w')
    (step : Engine.step P s d = .next u es) (found : s.external.task? pid1 = some task)
    (held : Coverage.Carries task.phase en) (site : siteAt h s = .launch ∧ ¬Prepare h s)
    (ip : (Pid1Prov.savedIssueContext en).RIP = 0x4000ce) (ret : en.returnPoint.rip = 0x4000d0)
    (num : (Engine.syscallNumber en.context).toNat = 0) (st : DrainState h s (Pid1Prov.savedIssueContext en)) :
    ∀ v, Here u v → DrainState (h ++ [⟨s,d,u,es⟩]) u v := by
  obtain ⟨old,issue,live,overflow⟩ := st.at_issue ip
  have machine : Receive.ReachedMachineInv := fun inv => (source inv).machine
  have issued {c} (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) := by
    obtain ⟨nr,args,_⟩ := call_entry call pid found held
    have window := args ▸ issue.window ip
    exact outputData_readPipe source outputPipe inv next step site.1 call pid (nr.trans num)
      (fun act => silence inv site step call pid act) window live overflow
  intro v here
  rcases carried_edge returns source inv step found held v here with ⟨rfl,parked⟩ | ⟨val,c,rfl,call,pid,result⟩
  · by_cases seen : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1
    · obtain ⟨c,call,pid⟩ := seen
      obtain ⟨word,pending,_⟩ := issued call pid
      exact .issue issue (pending (parked c call pid)) word
    · have quiet := fun c call pid => seen ⟨c,call,pid⟩
      obtain ⟨_,_,_,_,_,_,coll,waited,_⟩ := live
      have same := (afterWait_noCall_frame machine inv step coll.active (by simp [waited]) quiet).2
        (fun sel => Sub.Pid1Stack.noCarries_of_selected sel found held)
      exact st.peer machine inv step quiet (fun a lo hi => same a ⟨by omega,by omega⟩)
  · obtain ⟨word,_,done_⟩ := issued call pid
    exact .result ⟨issue.regs.keep (fun r m => complete_regs en val r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)),
      complete_rax en val,.ret ret⟩ (done_ val result) word

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
