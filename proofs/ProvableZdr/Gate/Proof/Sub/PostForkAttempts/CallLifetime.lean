import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- A PID-1 call other than fork preserves the process bound at the old index and
cannot create a task. A completed wait may shrink either table. -/
theorem nonforkFrames {h s w d u es c i q} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr ≠ 57) :
    ProcessDomain u.external (outstandingChild h) ∧ QuietRest.Back s.external u.external := by
  obtain ⟨_,facts⟩ := mi.procs
  let old : Procs.Facts s.external (outstandingChild h) :=
    {facts with domain := inv.endpoint.refined.lifetime.domain}
  rcases Contracts.Attempt.call_cases cs.call with ⟨a,choice,_⟩ | ⟨a,choice⟩
  · change d = .reply a at choice
    subst d
    obtain ⟨ref,hit,num,regs,ret⟩ := Contracts.Attempt.call_reply rfl cs.call
    clear regs ret
    have selected := ref.selected
    have plain : ¬ ∃ call : KernelData.PendingSyscall s.external pid1,
        s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57 := by
      rintro ⟨call,found,number⟩
      revert ref hit num
      rw [cs.tid]
      intro ref hit num
      cases Option.some.inj (hit.symm.trans found)
      exact nr (by rw [num,number]; rfl)
    have domain : ProcessDomain u.external (outstandingChild h) := by
      apply Fields.Procs.reply_facts_with_fork inv mi old (by rw [selected]; exact nofun) step
      · exact fun after => after.domain
      · intro t _ other pending number _ _
        by_cases init : t = pid1
        · subst t; exact (plain ⟨other,pending,number⟩).elim
        · have allowed := mi.childCalls.pending_number init other
          rw [number] at allowed
          exact absurd allowed (by decide)
    exact ⟨domain,QuietRest.reply_back mi step old.domain domain plain⟩
  · change d = .resume c.tid a at choice
    subst d
    exact ⟨(QuietRest.resume_facts mi old step).domain,QuietRest.resume_back mi step⟩

theorem nonforkLifetime {h s w d u es c i q} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr ≠ 57)
    (keep : childAfter (outstandingChild h) ⟨s,d,u,es⟩ = outstandingChild h)
    (parent : ParentInWindow h ⟨s,d,u,es⟩) : ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨domain,back⟩ := nonforkFrames inv mi step cs nr
  apply QuietRest.lifetime_of_frames (e := ⟨s,d,u,es⟩) inv.endpoint.refined.lifetime keep domain back
  exact fun tid tracked => parent tid (by rwa [outstandingChild_snoc,keep])

/-- Kill and read leave the outstanding child index unchanged. -/
theorem killReadLifetime {h s w d u es c i q} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (number : c.nr = 62 ∨ c.nr = 0)
    (parent : ParentInWindow h ⟨s,d,u,es⟩) : ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  apply nonforkLifetime inv mi step cs (by omega) _ parent
  rcases number with kill | read
  · simp [childAfter,cs.call,cs.tid,kill]
  · simp [childAfter,cs.call,cs.tid,read]

theorem waitLifetime {h s w d u es c n i q f} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 61) (result : c.result = some n)
    (row : WaitRow ⟨s,d,u,es⟩ c (monAt installed h) q n f)
    (parent : ParentInWindow h ⟨s,d,u,es⟩) : ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  let e : Edge := ⟨s,d,u,es⟩
  by_cases keep : childAfter (outstandingChild h) e = outstandingChild h
  · exact nonforkLifetime inv src.machine step cs (by omega) keep parent
  obtain fork | ⟨tid,args,tracked,seen,arg,flags⟩ := Extra.ChildTrack.changes_child keep
  · obtain ⟨args,n,seen,_⟩ := fork
    have same := Option.some.inj (cs.call.symm.trans seen)
    have : c.nr = 57 := congrArg Call.nr same
    omega
  have same := Option.some.inj (cs.call.symm.trans seen)
  subst c
  have clear : outstandingChild (h ++ [e]) = none := by
    simp [outstandingChild_snoc,childAfter,tracked,seen,arg,flags]
  suffices alone : ProcessDomain u.external none by
    constructor
    · exact clear ▸ alone
    · intro t found; rw [clear] at found; cases found
    · intro t _ _ found; rw [clear] at found; cases found
  rcases Contracts.Attempt.call_cases seen with ⟨a,choice,_⟩ | ⟨a,choice⟩
  · change d = .reply a at choice
    subst d
    exact MTruncate.reply_wait_alone inv src.machine step seen rfl rfl rfl arg tracked
  · change d = .resume pid1 a at choice
    subst d
    obtain ⟨_,t,en,wait,found,phase,number,regs,_⟩ := Contracts.Attempt.call_resume
      (e := ⟨s,.resume pid1 a,u,es⟩) rfl seen
    obtain ⟨target,addr,usage,rfl⟩ := src.extra.stop.child_of_blocked_wait4 found phase (BitVec.eq_of_toNat_eq number.symm)
    obtain ⟨_,_,_,_,rfl,_,child,_,_,fd,mode⟩ := (src.extra.stop.blocked _ _ _ _ found phase (.inl rfl)).1
    rcases mode with rfl | rfl
    · have arg1 : (Engine.syscallArguments en.context).arg1 = BitVec.ofNat 64 tid.val := by
        change args = Engine.syscallArguments en.context at regs
        rwa [← regs]
      obtain ⟨_,small,_⟩ := ChildFds.engine_fork_origin inv tracked
      have fit : tid.val < 2^32 := Nat.lt_trans small (by decide)
      have val : child.val = tid.val := by rw [← fd,arg1]; simp [Nat.mod_eq_of_lt fit]
      have eq : child = tid := congrArg Tid.mk val
      subst child
      exact MTruncate.resume_wait_alone inv src.machine step seen rfl found phase tracked
    · have neg := Extra.ChildTrack.stale_wait_not_collected src.machine found phase step seen rfl
      exact (Int.not_lt.mpr (Int.natCast_nonneg tid.val) neg).elim

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
