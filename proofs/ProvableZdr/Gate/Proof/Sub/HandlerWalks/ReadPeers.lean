import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PeerKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadIterator
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Pid1OpenSites.Launch

private theorem no_peer {k : KernelData} (domain : ProcessDomain k none) :
    (∀ t, t ≠ pid1 → k.task? t = none) ∧ ∀ p, p ≠ .namespaceInit → k.process? p = none := by
  constructor
  · intro t off
    cases row : k.task? t with
    | none => rfl
    | some v =>
      have either := domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
      exact (off (either.resolve_right (by simp))).elim
  · intro p off
    cases row : k.process? p with
    | none => rfl
    | some v =>
      have either := domain.group p (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
      exact (off (either.resolve_right (by simp))).elim

/-- Once the monitor has the child's wait status, the process-domain bound excludes
every peer. The scalar read handler and its pipe retry preserve this same bound. -/
theorem read_peer_rows {h s w d u es c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 0) (iterator : LaunchReadWaitIterator)
    (marker : MarkerReadSite) (output : OutputReadSite) : PeerRows ⟨s,d,u,es⟩ := by
  obtain ⟨status,waited⟩ := (readSiteFacts inv site cs nr marker output).waited
  have done_ : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp only [Launch.activeChild,cs.active.1,Option.bind_some,cs.active.2,waited,Option.isSome_some,ite_true]
  obtain ⟨_,proc⟩ := mi.procs
  have before : Procs.Facts s.external none := {proc with domain := done_ ▸ inv.endpoint.refined.lifetime.domain}
  suffices es = [] ∧ Procs.Facts u.external none by
    obtain ⟨empty,after⟩ := this
    obtain ⟨tasks,groups⟩ := no_peer before.domain
    obtain ⟨tasks',groups'⟩ := no_peer after.domain
    exact ⟨empty,fun t off => (tasks' t off).trans (tasks t off).symm,
      fun p off => (groups' p off).trans (groups p off).symm⟩
  rcases Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨p,hit,num,_,_⟩ := Attempt.call_reply rfl cs.call
    revert p hit num
    rw [cs.tid]
    intro p hit num _
    obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec hit (mi.seccomp _ _ (Attempt.ref_task p).1) step
    have zero : Engine.syscallNumber p.entry.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    rw [zero] at dispatch
    exact ⟨read_reply_events inv mi p dispatch finish,Procs.TransferCall.readCompleted mi before p dispatch finish⟩
  · change d = .resume c.tid a at dec
    rw [cs.tid] at dec
    subst d
    obtain ⟨_,t,en,wait,found,phase,num,_,_⟩ := Attempt.call_resume rfl cs.call
    obtain ⟨f,rfl⟩ := (iterator inv mi site found phase (BitVec.eq_of_toNat_eq (num.symm.trans nr))).scalar
    have empty := (pipe_retry_frame inv found phase rfl trivial (fun _ => rfl) step).1
    obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
    exact ⟨empty,Procs.Retry.resume_pipe_read (Procs.HandlerState.of_machine mi before) mi.sockets found phase run⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
