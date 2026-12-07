import ProvableZdr.Gate.Contracts.Launch.ChildOutcome
import ProvableZdr.Gate.Contracts.Attempt.Premises

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser
namespace ChildPremises

/-- At an archived wait edge, the reached parent-process and signal
invariants discharge the seccomp and pending-signal fields of WaitSite. -/
theorem wait_site_of_rseq {h s w e c} (inv : Invariant installed h s w) (mem : e ∈ h)
    (status : c.args.arg2 ≠ 0) (arg4 : c.args.arg4 = 0)
    (rseq : ∀ t, e.before.external.task? pid1 = some t → t.rseqNotify = false)
    (blocked : ∀ t, e.before.external.task? pid1 = some t → ∀ entry reason,
      t.phase = .blocked entry reason → reason = .child (.pid ⟨(c.args.arg1.setWidth 32).toNat⟩) c.args.arg2 c.args.arg4) :
    Contracts.Attempt.WaitSite e c := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, archived⟩ := inv.archive pre.length e (by simp)
  obtain ⟨t, found, _, _, filters⟩ := archived.pid1Process.task
  exact ⟨status,arg4,⟨t,found,filters,rseq t found,archived.pid1Quiet.not_pending found,blocked t found⟩,
    archived.noKvm.files,archived.noKvm.vms⟩

/-- The attempt consumer's own observation type singles out the first
completed outcome on precisely the suffix selected by the fork witness. -/
theorem fork_outcome_split {h s w} {idx : Nat} {q : Attempt} {tid : Tid} {status : PipeId} (inv : Invariant installed h s w)
    (found : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid) :
    ∃ prior fork suffix c, attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix ∧
      fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧
      ∀ o, Contracts.Attempt.firstPreExecOutcome tid status suffix = some o →
        ∃ earlier edge later, suffix = earlier ++ edge :: later ∧
          Contracts.Attempt.preExecObservation tid status edge = some o ∧
          ∀ e ∈ earlier, Contracts.Attempt.preExecObservation tid status e = none := by
  obtain ⟨prior,fork,suffix,c,split,_,call,who,nr,result⟩ := forked_attempt_suffix inv found child
  refine ⟨prior,fork,suffix,c,split,call,who,nr,result,?_⟩
  intro o seen
  exact List.findSome?_eq_some_iff.mp seen

/-- When the prefix has no outstanding child, the reached domain excludes
the prospective PID before fork and the collected PID after a reap. -/
theorem absent_of_no_outstanding {h s w} {tid : Tid} (inv : Invariant installed h s w)
    (empty : outstandingChild h = none) (other : 1 < tid.val) :
    s.external.process? tid.toProcessId = none := by
  cases found : s.external.process? tid.toProcessId with
  | none => rfl
  | some p =>
    have mem : tid.toProcessId ∈ s.external.processes := by
      change s.external.processes.get? tid.toProcessId = some p at found
      have present : (s.external.processes.get? tid.toProcessId).isSome := by rw [found]; rfl
      simpa using present
    rcases inv.endpoint.refined.lifetime.domain.group _ mem with init | child
    · have val := congrArg ProcessId.val init
      change tid.val = 1 at val
      omega
    · simp [empty] at child

/-- The first marker observation certifies a completed one-byte write by
the forked TID to the recorded status pipe. -/
theorem marker_write_call {tid status e}
    (observed : Contracts.Attempt.preExecObservation tid status e = some .markerWritten) :
    ∃ c file, e.call = some c ∧ c.tid = tid ∧ c.nr = 1 ∧ c.args.arg3 = 1 ∧
      e.callFile c = some file ∧ file.target = .pipe status ∧ c.result = some 1 := by
  unfold Contracts.Attempt.preExecObservation at observed
  split at observed <;> try contradiction
  cases call : e.call with
  | none => simp [call] at observed
  | some c =>
    by_cases who : c.tid = tid
    case neg => simp [call, guard, who, failure, Alternative.failure] at observed
    by_cases nr : c.nr = 1
    case neg => simp [call, guard, who, nr, failure, Alternative.failure] at observed
    by_cases size : c.args.arg3 = 1#64
    case neg =>
      simp [call, guard, who, nr, failure, Alternative.failure] at observed
      rw [if_neg size] at observed
      contradiction
    cases target : e.callFile c with
    | none => simp [call, who, nr, size, target, guard] at observed
    | some file =>
      by_cases test : (file.target == .pipe status) = true
      · cases result : c.result with
        | none => simp [call, who, nr, size, target, guard, test, result] at observed
        | some n =>
          by_cases one : n = 1
          · have actual : file.target = .pipe status := by
              cases kind : file.target with
              | pipe id =>
                rw [kind] at test
                change (id == status) = true at test
                rw [beq_iff_eq.mp test]
              | _ => rw [kind] at test; contradiction
            exact ⟨c,file,rfl,who,nr,size,target,actual,one ▸ result⟩
          · simp [call, who, nr, size, target, guard, test, result, one] at observed
      · simp [call, who, nr, size, target, guard, test, failure, Alternative.failure] at observed

/-- A positive parent read recorded as the attempt marker excludes the
empty-marker case, independently of subsequent child and scheduler edges. -/
theorem marker_ne_empty_of_read {e : Edge} {c : Call} {addr : BitVec 64} {n : Int} {bytes : ByteArray} {q : Attempt} (result : c.result = some n) (positive : 0 < n)
    (read : returnedBytes e c addr = some bytes) (recorded : q.marker = some bytes) :
    q.marker ≠ some .empty := by
  have nonneg : 0 ≤ n := by omega
  simp [returnedBytes, result, nonneg, guard] at read
  unfold memory at read
  cases ht : e.after.external.task? c.tid with
  | none => simp [ht] at read
  | some t =>
    cases hs : e.after.external.space? t.space with
    | none => simp [ht, hs] at read
    | some vm =>
      let raw := (vm.readPrefix e.after.external.backing .read addr.toNat n.toNat).bytes
      by_cases full : raw.length = n.toNat
      · have len := full
        dsimp only [raw] at len
        have eq : bytes = octets raw := by simpa [ht,hs,len,raw,guard] using read.symm
        intro empty
        have sizes := congrArg ByteArray.size (Option.some.inj (recorded.symm.trans empty))
        rw [eq] at sizes
        change raw.length = 0 at sizes
        omega
      · simp [ht,hs,guard,raw] at read full
        simp_all [guard, failure, Alternative.failure]
end ChildPremises
end ProvableZdr.Gate.Proof
