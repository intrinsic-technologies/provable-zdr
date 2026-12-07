import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Pid1OpenSites.Launch

/-- A sleep resumed while the child has a task is the parent's absolute monotonic
sleep. The measured wrapper and its caller fix both arguments at issue. -/
theorem liveSleepArgs {h s w tid t task entry sl} (inv : Invariant installed h s w)
    (out : outstandingChild h = some tid) (has : s.external.task? tid = some t)
    (found : s.external.task? pid1 = some task) (ph : task.phase = .blocked entry (.sleep sl)) :
    WaitMatches entry (.sleep sl) := by
  obtain ⟨nr,remains⟩ := inv.sourceFacts.extra.stop.pid1WaitArgs found ph
  obtain ⟨site,ret,regs,_⟩ := inv.machineInv.pid1Ctx.blocked found ph
  have pc : site = 0x400349 := BitVec.eq_of_toNat_eq (by
    exact (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _
      regs.row (by rw [nr]; rfl))
  have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
    change entry.returnPoint.rip - 2 = site
    rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨p,mem,lo,hi,chain⟩ := ChildReadEnds.ForkSlot.region inv inv.sourceFacts out has _
    (.inr ⟨_,_,found,.inr (.inl ⟨_,ph⟩),rfl⟩)
  rw [rip,pc] at lo hi
  have span := (by decide +kernel : ∀ p ∈ ChildReadEnds.forkWaitSpans,
    p.lo ≤ 0x400349 → 0x400349 ≤ p.hi → p.chain = [0x403849]) p mem lo hi
  rw [span] at chain
  obtain ⟨pre,first,rest,issued⟩ := Contracts.Reply.entry_interval inv.reached ⟨task,found,.inr ⟨_,ph⟩⟩
  obtain ⟨_,prior⟩ := inv_split inv issued.split
  obtain ⟨ip,ins,origin⟩ := issued.issuedSaved prior prior.machineInv
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨_,run,selected,atIp⟩ := parentInstruction_source ins
  have atSleep := atIp.trans (eq.trans pc)
  obtain ⟨_,en,row,phase,entered,_⟩ := stepSpec_of_syscall
    (pc := 0x400349) (by decide +kernel) prior selected atSleep (run ▸ issued.step)
  have args : Engine.syscallArguments entry.context =
      Engine.syscallArguments (ThreadContext.capture first.before) := by
    obtain ⟨_,hit,pending | ⟨_,blocked⟩⟩ := issued.after
    · cases Option.some.inj (row.symm.trans hit)
      cases Task.Phase.syscall.inj (phase.symm.trans pending)
      exact entered.arguments
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked; cases blocked
  rw [ExecIsolation.SleepSiteProof.stack_of_interval issued atSleep] at chain
  have notOther : ¬ [0x400951] <+: callSites pre ∧ ¬ [0x400f56] <+: callSites pre := by
    obtain ⟨tl,htl⟩ := chain
    constructor <;> rintro ⟨tl',htl'⟩ <;> rw [← htl] at htl' <;> simp at htl'
  obtain ⟨_,di,si,_⟩ := ExecIsolation.SleepSiteProof.issue_args prior selected atSleep notOther
  have absolute : (Engine.syscallArguments entry.context).arg2 = 1 := args ▸ si
  refine ⟨by rw [nr]; rfl,args ▸ di,absolute,?_,rfl⟩
  cases rem : sl.remainder with
  | none => rfl
  | some ptr =>
    have zero := (remains ptr rem).1
    rw [absolute] at zero
    contradiction

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
