import ProvableZdr.Gate.Proof.Sub.EmitCuts.CloseEffect
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotSource
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A non-fork PID-1 call cannot create a task or a process. A collecting wait
can shrink this bound further, to PID 1 alone. -/
private theorem callDomain {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (apart : c.nr ≠ 57) : ProcessDomain u.external (outstandingChild h) ∧ QuietRest.Back s.external u.external := by
  obtain ⟨_,facts⟩ := mi.procs
  let old : Procs.Facts s.external (outstandingChild h) := {facts with domain := inv.endpoint.refined.lifetime.domain}
  rcases issued.packet with ⟨a,rfl,cur,_⟩ | ⟨a,_,_,_,rfl,_⟩
  · obtain ⟨ref,hit,num,_,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl issued.observed
    have noFork : ¬ ∃ call : KernelData.PendingSyscall s.external pid1,
        s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57 := by
      rintro ⟨p,hp,n⟩
      revert ref hit num
      rw [issued.parent]
      rintro ref hit num
      cases Option.some.inj (hp.symm.trans hit)
      exact (apart (by rw [num,n]; rfl)).elim
    have domain : ProcessDomain u.external (outstandingChild h) := by
      apply Fields.Procs.reply_facts_with_fork inv mi old (fun idle => by change s.external.current = some pid1 at cur; rw [idle] at cur; cases cur) step (·.domain)
      intro tid r call pending number _ _
      by_cases same : tid = pid1
      · subst tid
        exact (noFork ⟨_,pending,number⟩).elim
      · have allowed := mi.childCalls.pending_number same call
        rw [number] at allowed
        exact absurd allowed (by decide)
    exact ⟨domain, QuietRest.reply_back mi step old.domain domain noFork⟩
  · exact ⟨(QuietRest.resume_facts mi old step).domain, QuietRest.resume_back mi step⟩

private theorem blockedExact {h s w d u es c} {tid : Tid} (inv : Invariant installed h s w)
    (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (small : tid.val < pidMaxLimit)
    {t en wt} (found : s.external.task? pid1 = some t) (ph : t.phase = .blocked en wt) :
    ∃ addr, wt = .child (.pid tid) addr 0 := by
  rcases issued.packet with ⟨a,rfl,_⟩ | ⟨_,task,entry,wait,_,f,p,_,_,_,number,args⟩
  · obtain ⟨ref,_,_,_,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl issued.observed
    obtain ⟨row,pending,_⟩ := Contracts.Attempt.ref_task ref
    have rowP : s.external.task? pid1 = some ref.task := issued.parent ▸ row
    cases Option.some.inj (rowP.symm.trans found)
    rw [pending] at ph
    cases ph
  · cases Option.some.inj (f.symm.trans found)
    obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (p.symm.trans ph)
    have stop := inv.sourceFacts.extra.stop
    obtain ⟨target,addr,usage,rfl⟩ := stop.child_of_blocked_wait4 f p (BitVec.eq_of_toNat_eq (number.symm.trans nr))
    obtain ⟨_,_,_,_,zero,_,child,_,_,width,kind⟩ := (stop.blocked pid1 _ _ _ f p (.inl rfl)).1
    rw [← args,arg] at width
    have lt32 : tid.val < 2^32 := by unfold pidMaxLimit at small; omega
    have eq : child.val = tid.val := by
      rw [← width]
      simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt32]
    have same : child = tid := by cases child; cases tid; simp_all
    subst same zero
    rcases kind with rfl | rfl
    · exact ⟨_,rfl⟩
    · exact (MTruncate.noStaleWait_of_source inv inv.sourceFacts _ _ _ _ f p).elim

theorem cleanupLifetime {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (nr : c.nr ∈ cleanupNumbers) : ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  let e : Edge := ⟨s,d,u,es⟩
  have seen : e.call = some c := issued.observed
  have who := issued.parent
  have noFork : c.nr ≠ 57 := by rintro n; rw [n] at nr; exact (by decide : 57 ∉ cleanupNumbers) nr
  by_cases keep : childAfter (outstandingChild h) e = outstandingChild h
  · obtain ⟨domain,back⟩ := callDomain inv mi step issued noFork
    apply QuietRest.lifetime_of_frames (e := e) inv.endpoint.refined.lifetime keep domain back
    intro tid tracked current user
    have after := cleanupAfter (currentKernelPc inv) inv mi step seen who nr
    have ret := after.live ⟨current,user⟩
    simp only [cleanupRets,List.mem_cons,List.not_mem_nil,or_false] at ret
    rcases ret with pc|pc|pc|pc|pc|pc|pc|pc <;> rw [pc] <;> decide
  · have cleared : ∃ tid, outstandingChild h = some tid ∧ c.nr = 61 ∧
        c.result = some (Int.ofNat tid.val) ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0 := by
      unfold childAfter at keep
      simp only [seen,who,ne_eq,not_true_eq_false,ite_false] at keep
      split at keep
      · contradiction
      · rename_i n number result
        split at keep
        · split at keep
          · rename_i match_
            exact ⟨_,by assumption,number,match_.1 ▸ result,match_.2⟩
          · contradiction
        · exact (keep (Eq.symm (by assumption))).elim
      · contradiction
    obtain ⟨tid,tracked,wait,result,arg,flags⟩ := cleared
    have alone := MTruncate.reap_alone_tracked e tid inv mi step ⟨c,seen,who,wait,result⟩ tracked
      (fun q call => (Option.some.inj (seen.symm.trans call)) ▸ arg)
      (fun _ _ _ found ph => blockedExact inv issued wait arg ((MTruncate.bounds_of_inv inv tid tracked).2) found ph)
    have child : outstandingChild (h ++ [e]) = none := by simp [outstandingChild_snoc,childAfter,seen,who,tracked,wait,result,arg,flags]
    change ChildLifetime (h ++ [e]) e.after
    exact ⟨child.symm ▸ alone, by simp [child], by simp [child]⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
