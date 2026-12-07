import ProvableZdr.Gate.Proof.Machine.Extra.ForkSeed
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackRetired
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Only a successful reply needs the channel identities and contents from the
parent's preparation. A failure creates no child and retains the old index. -/
theorem track_fork_reply {h s w u answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (source : PendingForkAt s) (mapping : ParentBssValid s.external)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (prepared : ∀ args n, (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some n⟩ →
      0 < n → ∃ p, MonitorAtFork h p ∧ DescriptorsAtFork s p ∧ FilledAtFork s p ∧ RootCwd s pid1) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  obtain ⟨v,last,returned,raw,seen,bounds,post⟩ := fork_return_rows inv mi pending number step
  rcases bounds with negative | ⟨lo,_⟩
  · have keeps : outstandingChild (h ++ [e]) = outstandingChild h := by
      rw [outstandingChild_snoc]
      simp [e,childAfter,seen,Int.not_lt.mpr (Int.le_of_lt negative)]
    cases index : outstandingChild h with
    | none => exact of_no_child (keeps.trans index)
    | some t =>
      obtain ⟨lo,_,_⟩ := ChildFds.engine_fork_origin inv index
      have other : t ≠ pid1 := fun eq => by have same : t.val = 1 := congrArg Tid.val eq; omega
      have same := fork_nonpositive_keeps_kernel call.selected (Int.le_of_lt negative) raw
      have absent : u.external.task? t = none := by
        simp only [post,task?_setTask,Ne.symm other,↓reduceIte,same]
        obtain ⟨_,facts⟩ := mi.procs
        cases found : s.external.task? t with
        | none => rfl
        | some task =>
          have alone := (facts.fork call pending number).task t
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
          exact nomatch alone.resolve_left other
      exact track_retired inv mi old step (keeps.trans index) absent
        (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)
  · have positive : 0 < v.toInt := by omega
    obtain ⟨p,monitor,descriptors,filled,cwd⟩ := prepared _ _ seen positive
    let tid : Tid := ⟨v.toInt.toNat⟩
    have signed : Int.ofNat tid.val = v.toInt := Int.toNat_of_nonneg (Int.le_of_lt positive)
    have child : 1 < tid.val := by change 1 < v.toInt.toNat; omega
    obtain ⟨birth,row⟩ := born_of_reply (tid := tid) (p := p) inv mi past machines source pending number
      step (signed ▸ seen) monitor descriptors filled cwd
      (KernelFrame.fork_child_bytes_of_mapping inv mi mapping step (signed ▸ seen) child)
    exact track_fork inv mi machines past old step (signed ▸ seen) birth row

end ProvableZdr.Gate.Proof.Extra.ChildTrack
