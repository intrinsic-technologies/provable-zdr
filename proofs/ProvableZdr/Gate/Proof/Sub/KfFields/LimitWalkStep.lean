import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInitHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitEffect
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.ChildTrack

private theorem site_exists {tid es vs e} (sites : SiteRows tid es vs) (mem : e ∈ es) : ∃ val, Site tid e val := by
  induction sites with
  | nil => cases mem
  | cons row _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,row⟩
    · exact ih later

private theorem reply_seen {s u : KernelState} {answers es id}
    (call : KernelData.PendingSyscall s.external id) (pending : s.external.pendingSyscall? id = some call) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = id ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat := by
  simp only [Edge.call,call.selected,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  exact ⟨_,rfl,rfl,rfl⟩

/-- Between the selected fork and first exec, the trace identifies both an ordinary edge and
an actual prlimit setter. The exclusions are the fork and exec window of that attempt. -/
theorem walk_effect {h s w d u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (noExec : executed ⟨s,d,u,es⟩ tid = false)
    (measured : isSetter tid ⟨s,d,u,es⟩ = true → ∃ val, Site tid ⟨s,d,u,es⟩ val) :
    Effect tid.toProcessId (setting tid ⟨s,d,u,es⟩) s.external u.external := by
  by_cases active : isSetter tid ⟨s,d,u,es⟩ = true
  · obtain ⟨val,answers,c,rfl,called,zero,self,res,input,output,bytes⟩ := measured active
    simp only [isSetter,called,Option.any_some,Bool.and_eq_true,beq_iff_eq] at active
    obtain ⟨call,pend,nr,_,_⟩ := Contracts.Attempt.call_reply rfl called
    obtain ⟨rfl,number⟩ := active
    exact setter_effect mi call pend (BitVec.eq_of_toNat_eq (nr.symm.trans number)) called zero self input output bytes step
  · have absent : setting tid ⟨s,d,u,es⟩ = none := by simp [setting,active,guard,failure,Alternative.failure]
    rw [absent]
    apply Effect.of_back
    by_cases replying : ∃ a, d = .reply a
    · obtain ⟨answers,rfl⟩ := replying
      cases KernelFrame.reply mi step with
      | @syscall id call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
        apply Back.trans _ (.stored stored)
        by_cases root : id = pid1
        · subst id
          apply parent _ inv mi call ran
          intro nr
          obtain ⟨_,_,_,_,seen,_⟩ := fork_return_rows inv mi pending nr step
          exact (noFork _ _ seen rfl rfl rfl).elim
        · apply child_raw _ mi call root ran
          · intro nr same
            have eq : tid = id := congrArg ProcessId.leaderTid same
            obtain ⟨c,seen,who,number⟩ := reply_seen (u := u) (answers := answers) (es := es) call pending
            exact active (by simp [isSetter,seen,who,number,nr,eq])
          · intro nr ip sp out same
            have eq : tid = id := congrArg ProcessId.leaderTid same
            obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
            subst tid
            rw [nr] at ran
            change Syscalls.execute s.external 59#64 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r at ran
            simp [executed,sel,row,phase,pending,nr,ran,out] at noExec
      | @start _ _ _ _ _ _ _ _ _ _ _ _ _ _ groups stored _ _ => exact (Back.tables groups).trans (.stored stored)
      | @exit _ _ _ _ cur row phase ran done_ _ _ _ _ _ _ _ => exact exit_reply _ mi cur row phase ran done_
    · exact other_step mi _ step (fun a eq => replying ⟨a,eq⟩)

theorem walk_effects {tid : Tid} {xs : List Edge} (measured : SiteRows tid (xs.filter (isSetter tid)) siteValues)
    (supported : ∀ e ∈ xs, ∃ h w, Invariant installed h e.before w ∧ MachineInv e.before ∧
      Engine.step P e.before e.decision = .next e.after e.events)
    (noFork : ∀ e ∈ xs, ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (noExec : ∀ e ∈ xs, executed e tid = false) :
    ∀ e ∈ xs, Effect tid.toProcessId (setting tid e) e.before.external e.after.external := by
  rintro ⟨s,d,u,es⟩ mem
  obtain ⟨h,w,inv,mi,step⟩ := supported _ mem
  exact walk_effect inv mi step (noFork _ mem) (noExec _ mem) fun active =>
    site_exists measured (List.mem_filter.mpr ⟨mem,active⟩)

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
