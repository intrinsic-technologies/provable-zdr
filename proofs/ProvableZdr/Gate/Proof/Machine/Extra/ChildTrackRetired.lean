import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackStep

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

theorem retired_of_absent {s : KernelState} {tid p} (absent : s.external.task? tid = none) :
    Holds rules tid p .retired s := by
  refine ⟨⟨absent,?_⟩,absent⟩
  intro _ task _ _ found
  cases absent.symm.trans found

/-- When the outstanding child is physically gone its own prior incarnation
moves to retired. A new positive fork cannot produce this endpoint: its
physical child would still be parked in the target table. -/
theorem track_retired {h s w d u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ChildTrack rules h s) (step : Engine.step P s d = .next u es)
    (index : outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid) (absent : u.external.task? tid = none)
    (header : HeaderNoChild (h ++ [⟨s,d,u,es⟩]) u) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  let edge : Edge := ⟨s,d,u,es⟩
  apply extend (e := edge) old step header
  · intro t args n _ seen pos id
    have newIndex : outstandingChild (h ++ [edge]) = some t := by
      rw [outstandingChild_snoc,id]
      simp [childAfter,seen,pos]
    have same : t = tid := Option.some.inj (newIndex.symm.trans index)
    have val : Int.ofNat tid.val = n := by rw [←same,id]; exact Int.toNat_of_nonneg (Int.le_of_lt pos)
    rcases fork_observation_origin seen rfl rfl with ⟨answers,choice,call,ref,nr⟩ | ⟨_,_,_,_,_,found,blocked,nr⟩
    · change d = .reply answers at choice
      subst d
      obtain ⟨task,_,_,found,_⟩ := (forkCopies_of_reply inv mi ref (BitVec.toNat_inj.mp nr) step (val ▸ seen)).tables
      cases absent.symm.trans found
    · exact (mi.pid1Ctx.blocked_number found blocked nr).elim
  · intro t pre f tail p ph _ _ _ walk _ tracked
    have same : t = tid := Option.some.inj (tracked.symm.trans index)
    subst t
    refine ⟨.retired,?_,retired_of_absent absent⟩
    cases ph <;> exact absent

/-- Re-selecting the current task makes no physical update. Its existing
phase takes the actual schedule edge, including when the task is retired. -/
theorem track_current_schedule {h s u es tid} (old : ChildTrack rules h s) (current : s.external.current = some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  obtain ⟨states,events⟩ := Procs.schedule_current_identity current step
  subst u
  subst es
  let e : Edge := ⟨s,.schedule tid,s,[]⟩
  have index : outstandingChild (h ++ [e]) = outstandingChild h := outstandingChild_snoc h e
  apply extend (e := e) old step
  · exact fun ctx view pc => index.trans (old.1 ctx view pc)
  · intro _ _ _ _ seen
    change none = some _ at seen
    cases seen
  · intro t pre f tail p ph _ _ _ walk _ _
    refine ⟨ph,?_,walk.last⟩
    cases ph <;> first | exact Or.inl rfl | rfl | exact walk.last.2

end ProvableZdr.Gate.Proof.Extra.ChildTrack
