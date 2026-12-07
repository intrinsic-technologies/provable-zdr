import ProvableZdr.Gate.Contracts.Launch.ChildPremises

namespace ProvableZdr.Gate.Proof.ChildPremises
open Spec Spec.Gate LinuxUser
namespace Assembly
open Contracts.Attempt

/-- Obligations for the selected fork of an emitting attempt. The marker
premise concerns the actual positive read and the bytes the monitor retained. -/
structure ForkFacts (h : List Edge) (q : Attempt) (tid : Tid) (status : PipeId)
    (prior : List Edge) (fork : Edge) (suffix : List Edge) : Prop where
  fresh : fork.before.external.process? tid.toProcessId = none
  beforeFork : ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 61 ∧ c.nr ≠ 62
  uniqueKill : ∀ (j j' : Nat) (x x' : Edge) (c c' : Call) (r r' : Int),
    suffix[j]? = some x → suffix[j']? = some x' → x.call = some c → x'.call = some c' →
    c.tid = pid1 → c'.tid = pid1 → c.nr = 62 → c'.nr = 62 → c.result = some r → c'.result = some r' → j = j'
  lifetime : ∀ (j : Nat) (x : Edge), (fork :: suffix)[j]? = some x →
    ((x.after.external.process? tid.toProcessId).isSome = true ↔
      ∀ (i : Nat) (y : Edge), i ≤ j → (fork :: suffix)[i]? = some y → ¬Reaps tid y)
  waitRegisters : ∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 →
    c.args.arg4 = 0 ∧ ∀ t, e.before.external.task? pid1 = some t → t.rseq = none ∧ t.rseqNotify = false
  waitCall : ∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 →
    c.args.arg2 ≠ 0 ∧ ∀ t, e.before.external.task? pid1 = some t → ∀ entry reason,
      t.phase = .blocked entry reason →
        reason = .child (.pid ⟨(c.args.arg1.setWidth 32).toNat⟩) c.args.arg2 c.args.arg4
  pendingExit : Contracts.Attempt.firstPreExecOutcome tid status suffix = none →
    KilledOrLoader ⟨h,none⟩ q tid suffix
  untilOutcome : ∀ earlier edge later o, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, Contracts.Attempt.preExecObservation tid status x = none) →
    Contracts.Attempt.preExecObservation tid status edge = some o →
    KilledOrLoader ⟨h,none⟩ q tid (earlier ++ [edge])
  blockedExit : ∀ earlier edge later, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, Contracts.Attempt.preExecObservation tid status x = none) →
    Contracts.Attempt.preExecObservation tid status edge = some .reporterBlocked →
    KilledOrLoader ⟨h,none⟩ q tid later
  markerRead : ∀ earlier edge later, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, Contracts.Attempt.preExecObservation tid status x = none) →
    ∀ c file, edge.call = some c → c.tid = tid → c.nr = 1 → c.args.arg3 = 1 →
    edge.callFile c = some file → file.target = .pipe status → c.result = some 1 →
    ∀ bytes, q.marker = some bytes → ∃ (read : Edge) (call : Call) (addr : BitVec 64) (n : Int),
      call.result = some n ∧ 0 < n ∧ returnedBytes read call addr = some bytes

theorem childOutcome_of_fork_facts
    (reached : ∀ {h s}, BootPrefix installed h s → PermittedCalls installed h → ∃ w, Invariant installed h s w)
    (facts : ∀ {h s w idx q tid status}, Invariant installed h s w →
      (monAt installed h).attempts[(idx : Nat)]? = some q → q.emittedReply.isSome = true →
      q.child = some tid → q.pipes[2]? = some status →
      ∀ prior fork suffix c, attemptEdges ⟨h,none⟩ q = prior ++ fork :: suffix →
        fork.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some (Int.ofNat tid.val) →
        ForkFacts h q tid status prior fork suffix) : ChildOutcome installed := by
  intro h s boot allowed idx q tid status record emits child pipe
  obtain ⟨w, inv⟩ := reached boot allowed
  obtain ⟨prior,fork,suffix,c,split,call,who,nr,result,first⟩ := fork_outcome_split (status := status) inv record child
  have f := facts inv record emits child pipe prior fork suffix c split call who nr result
  obtain ⟨lo, hi, _⟩ := (inv.endpoint.refined.attempts.processes idx q record).child tid child
  have waitSite : ∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 → WaitSite e c := by
    intro e member wait seen parent waitNr
    have inside : e ∈ attemptEdges ⟨h,none⟩ q := by simp [split, member]
    have archived : e ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inside)
    obtain ⟨arg4, rseq⟩ := f.waitRegisters e member wait seen parent waitNr
    obtain ⟨pointer, blocked⟩ := f.waitCall e member wait seen parent waitNr
    exact wait_site_of_rseq inv archived pointer arg4 (fun t found => (rseq t found).2) blocked
  refine ⟨prior,fork,suffix,c,split,call,who,nr,result,lo,hi,f.fresh,
    f.beforeFork,f.uniqueKill,f.lifetime,waitSite,?_⟩
  cases seen : Contracts.Attempt.firstPreExecOutcome tid status suffix with
  | none => exact f.pendingExit seen
  | some o =>
    obtain ⟨earlier,edge,later,cut,obs,pending⟩ := first o seen
    refine ⟨earlier,edge,later,cut,obs,pending,f.untilOutcome _ _ _ _ cut pending obs,?_⟩
    cases o with
    | execCommitted => trivial
    | reporterBlocked => exact f.blockedExit _ _ _ cut pending obs
    | markerWritten =>
      intro empty
      obtain ⟨write,file,atWrite,tidEq,num,len,opened,target,one⟩ := marker_write_call obs
      obtain ⟨read,call,addr,n,res,pos,got⟩ :=
        f.markerRead _ _ _ cut pending write file atWrite tidEq num len opened target one _ empty
      exact marker_ne_empty_of_read res pos got empty empty

end Assembly
end ProvableZdr.Gate.Proof.ChildPremises
