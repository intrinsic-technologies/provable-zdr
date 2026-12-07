import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Only a reply or resume exposes a saved syscall. The trace's actor is exactly
the TID from whose task the syscall context was read. -/
theorem actor_of_call {e : Edge} {c : Call} (observed : e.call = some c) :
    e.actor = some c.tid := by
  obtain ⟨s,d,u,es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    unfold Edge.call at observed
    simp only [bind, Option.bind] at observed
    cases current : s.external.current with
    | none => simp [current] at observed
    | some tid =>
      rw [current] at observed
      cases pending : s.external.pendingSyscall? tid with
      | none => simp [pending] at observed
      | some ref =>
        simp [pending] at observed
        subst c
        exact current
  case resume tid answers =>
    unfold Edge.call at observed
    simp only [bind, Option.bind] at observed
    cases src : s.external.task? tid with
    | none => simp [src] at observed
    | some t =>
      rw [src] at observed
      cases phase : t.phase <;> simp [phase] at observed
      subst c
      rfl

private theorem init_user {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    s.external.current = some pid1 ∧ (s.external.pendingSyscall? pid1).isNone = true ∧
      ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  exact ⟨rfl,rfl,_,rfl,rfl⟩

private theorem boot_user {b s} (loaded : sBoot installed gateElf b = some s) :
    s.external.current = some pid1 ∧ (s.external.pendingSyscall? pid1).isNone = true ∧
      ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe,Except.toOption] at loaded
  | ok image =>
    simp only [exe,Except.toOption] at loaded
    exact init_user (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded

theorem shape_before_pid1_call {h s d u es c w} (inv : Invariant installed h s w)
    (observed : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) :
    ModelFileShape s.external.fileSystem := by
  cases inv.reached with
  | @boot b _ ok loaded =>
    obtain ⟨current,pending,t,task,phase⟩ := boot_user loaded
    have actor := (actor_of_call observed).trans (congrArg some pid)
    have missing := Option.isNone_iff_eq_none.mp pending
    cases d <;> try contradiction
    case reply answers => simp [Edge.call,current,missing] at observed
    case resume tid answers =>
      change some tid = some pid1 at actor
      cases Option.some.inj actor
      simp [Edge.call,task,phase] at observed
  | @snoc hist before d' _ events _ _ =>
    exact shape_after (inv.edges ⟨before,d',s,events⟩ (by simp)).files

end ProvableZdr.Gate.Proof.Files
