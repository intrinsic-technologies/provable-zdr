import ProvableZdr.Gate.Proof.Sub.Pid1Table.CloseSites

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Census Census.Prov CallSetup
open Sub.Pid1OpenSites Sub.Pid1FdSources Sub.Kept

/-- The observed zero result selects the successful branch of the ledger close. -/
theorem closed_slot_effect_of_agreement (agree : SourceAgreement) {h s w d u es n}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (event : ClosedSlot n ⟨s,d,u,es⟩) :
    (pid1FdLedger h n).isSome = true ∧ pid1FdLedger (h ++ [⟨s,d,u,es⟩]) n = none := by
  obtain ⟨a,dec,_,_⟩ := close_site_of_event inv src event
  subst d
  obtain ⟨c,seen,pid,nr,fd,result⟩ := event
  have info := Contracts.Attempt.call_reply rfl seen
  rw [pid] at info
  obtain ⟨ref,pending,num,args,_⟩ := info
  have number := BitVec.eq_of_toNat_eq (y := (3 : BitVec 64)) (num.symm.trans nr)
  obtain ⟨r,v,ran,out,eff⟩ := ledger_close inv src.machine step pending number (agree inv src)
  rw [args] at fd
  rcases eff with ⟨bad,_,_⟩ | ⟨_,held,free,_⟩
  · obtain ⟨r',dispatch,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
    rw [nr,args] at dispatch
    obtain rfl := Except.ok.inj (dispatch.symm.trans ran)
    have tasks := (Files.close_dispatch_tables src.machine.sockets ran).2.1
    have reported := Files.quiet_reply_result seen pid out
      (fun _ got => inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) finish
    rw [result,bad] at reported
    exact absurd reported (by decide)
  · exact fd ▸ ⟨held,free⟩

/-- At the marker and heartbeat close calls, the boot ledger contains no slot two. -/
theorem close_two_not_boot_of_agreement (agree : SourceAgreement) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (event : ClosedSlot 2 ⟨s,d,u,es⟩)
    {c : Nat} (site : c = 0x400a6c ∨ c = 0x4005cb) : ¬ [c] <+: callSites h := by
  intro chain
  obtain ⟨_,_,call,_,_,ip,_,_⟩ := close_site_of_event inv src event
  have occupied := (closed_slot_effect_of_agreement agree inv src step event).1
  have free : pid1FdLedger h 2 = none := by
    rcases site with rfl | rfl
    · have result := boot_claim_of_agreement agree inv src .b2 (here_pending call)
        ⟨⟨0x400220,0x400232,[0x400a6c]⟩,by decide,by rw [ip]; decide,by rw [ip]; decide,chain⟩
      rcases result with ⟨_,allFree⟩ | ⟨_,_,others⟩
      · exact allFree 2
      · exact others 2 (by decide)
    · have result := boot_claim_of_agreement agree inv src .e5 (here_pending call)
        ⟨⟨0x400220,0x400232,[0x4005cb]⟩,by decide,by rw [ip]; decide,by rw [ip]; decide,chain⟩
      rcases result with ⟨_,_,_,others⟩ | ⟨_,_,others⟩
      · exact others 2 (by decide)
      · exact others 2 (by decide) (by decide)
  simp [free] at occupied

end ProvableZdr.Gate.Proof.Sub.Pid1Table
