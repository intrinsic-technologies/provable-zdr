import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A new lifetime is introduced only by a positive fork result. An existing
lifetime appends this one decision; all earlier prefix identities stay fixed. -/
theorem extend {r h e} (old : ChildTrack r h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (header : HeaderNoChild (h ++ [e]) e.after)
    (born : ∀ t args n, outstandingChild h ≠ some t →
      e.call = some ⟨pid1,57,args,some n⟩ → 0 < n → t = ⟨n.toNat⟩ →
      ∃ p, Birth h e t p ∧ Holds r t p (.setup 0) e.after)
    (survives : ∀ t pre f tail p a, h = pre ++ f :: tail → Birth pre f t p →
      (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some t) →
      Walk r t p f.after tail a e.before → outstandingChild h = some t →
      outstandingChild (h ++ [e]) = some t →
      ∃ b, r.edge t p a e b ∧ Holds r t p b e.after) : ChildTrack r (h ++ [e]) e.after := by
  refine ⟨header,?_⟩
  intro t last
  by_cases existing : outstandingChild h = some t
  · obtain ⟨pre,f,tail,p,a,cut,birth,live,walk⟩ := old.2 t existing
    obtain ⟨b,edge,row⟩ := survives t pre f tail p a cut birth live walk existing last
    refine ⟨pre,f,tail ++ [e],p,b,by simp [cut],birth,?_,walk.step step edge row⟩
    intro j bound
    by_cases early : j ≤ tail.length
    · simpa only [List.take_append_of_le_length early] using live j early
    · have full : j = (tail ++ [e]).length := by simp at bound ⊢; omega
      rw [full, List.take_length]
      simpa [cut] using last
  · have observed := (privconst% ProvableZdr.Gate.Proof.Machine.EngineForkHistory
      ProvableZdr.Gate.Proof.ChildFds.new_child_fork) existing ((outstandingChild_snoc h e) ▸ last)
    obtain ⟨args,n,called,positive,id⟩ := observed
    obtain ⟨p,birth,row⟩ := born t args n existing called positive id
    exact ⟨h,e,[],p,.setup 0,rfl,birth,fun _ _ => by simpa using last,.born row⟩

/-- A task with a saved or installed user context is present in the physical task table. -/
private theorem resume_found {s t r} (saved : taskResume? s t = some r) :
    ∃ task, s.external.task? t = some task := by
  cases found : s.external.task? t with
  | none => simp [taskResume?,found] at saved
  | some task => exact ⟨task,rfl⟩

/-- Only the task part of the process domain is needed to project a child
setup row. The saved context itself supplies the physical task lookup. -/
def TaskBound (h : List Edge) (s : KernelState) : Prop :=
  ∀ tid task, tid ≠ pid1 → s.external.task? tid = some task → outstandingChild h = some tid

theorem TaskBound.of_domain {h s} (domain : ProcessDomain s.external (outstandingChild h)) : TaskBound h s :=
  fun tid _ other found => ((domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))).resolve_left other).symm

theorem childSetup_of_bound {h s} (track : ChildTrack rules h s) (bound : TaskBound h s) : ChildSetup s := by
  intro t r other preExec saved
  obtain ⟨task,found⟩ := resume_found saved
  obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := track.2 t (bound t task other found)
  have last := walk.last.2
  cases ph with
  | setup j => exact ⟨j.val,(last r saved).1,(last r saved).2.1⟩
  | reporter j => exact ⟨j.val,(last.1 r saved).1,(last.1 r saved).2.1⟩
  | engine => exact (preExec last).elim
  | retired => cases last.symm.trans found
  | engineExit | loaderDeath | killed | reporterExit => cases last.symm.trans saved

end ProvableZdr.Gate.Proof.Extra.ChildTrack
