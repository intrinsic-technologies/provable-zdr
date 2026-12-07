import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitStageGrowth

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs KernelFrame

private def NoParentGrowth (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ {c : Context} {a n rem}, S c.kernel → op.run c ≠ .error (.input (.grewStack 0 a n rem))

private theorem loop {α β : Type} (S : KernelData → Prop) (xs : List α) (v : β) (f : α → β → SysM (ForInStep β))
    (ok : ∀ x v, Files.WriteActions.KernelKeeps S (f x v)) (err : ∀ x v, NoParentGrowth S (f x v)) :
    NoParentGrowth S (forIn xs v f) := by
  intro c a n rem state bad
  induction xs generalizing c v with
  | nil => cases bad
  | cons x xs ih =>
    rw [List.forIn_cons] at bad
    rcases KWalk.run_bind_error bad with failed | ⟨step,mid,one,rest⟩
    · exact err x v state failed
    · cases step with
      | done => cases rest
      | yield next => exact ih (c := mid) next (ok x v state one) rest

private abbrev During (tid : Tid) (child : Option Tid) (k : KernelData) : Prop :=
  PrefixData k ∧ ExitGroupCall.State tid child {k with current := none}

private def advanceIf (tid : Tid) (clear : Option Bool) (due : Task.ExitWork → Bool) : SysM (ForInStep PUnit) := do
  let k := (← get).kernel
  if let some w := (k.task? tid).bind Task.exitWork then
    if due w then
      setKernel {k with current := some tid}
      let _ ← Exit.advance w clear
  pure (.yield ⟨⟩)

private theorem advanceIf_frame {tid child clear due} (off : tid ≠ pid1) :
    Files.WriteActions.KernelKeeps (During tid child) (advanceIf tid clear due) ∧
      NoParentGrowth (During tid child) (advanceIf tid clear due) := by
  have frame (c : Context) (start : During tid child c.kernel) {t w} (hit : c.kernel.task? tid = some t)
      (work : t.exitWork = some w) :
      let sel := {c with kernel := {c.kernel with current := some tid}}
      (∀ {v last}, (Exit.advance w clear).run sel = .ok (v,last) → During tid child last.kernel) ∧
      ∀ {a n rem}, (Exit.advance w clear).run sel ≠ .error (.input (.grewStack 0 a n rem)) := by
    obtain ⟨pk,st⟩ := start
    cases st with
    | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
    | active old =>
      have ph : t.phase = .exiting w := by
        unfold Task.exitWork at work; split at work <;> cases work; assumption
      have f := old.handler.facts.select (t := tid) (target := t) hit
        (fun _ _ h => by rw [ph] at h; cases h) (fun h => by rw [ph] at h; cases h) (by rw [ph]; rfl)
      have active := old.selection (some tid) f
      have pkSel := (AvoidRel.current (fun _ => True) c.kernel (some tid)).prefixData pk
      have apart : t.process ≠ .namespaceInit := fun eq => off
        (congrArg ProcessId.leaderTid ((old.handler.facts.leaders tid t hit).symm.trans eq))
      let sel := {c with kernel := {c.kernel with current := some tid}}
      constructor
      · intro v last ran
        have edges := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
          ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer) (P := fun _ => True)
          (ctx := sel) (work := w) (clear := clear) pkSel rfl hit off apart
        exact ⟨(edges.1 ran).1.prefixData pkSel,active.stage (ctx := sel) rfl hit ph off ran⟩
      · exact fun {a n rem} => advance (c := sel) pkSel active.handler.facts.waits rfl hit off apart
  constructor
  · intro c last v state ran
    unfold advanceIf at ran
    have ran := Transfers.run_get_bind ran
    cases hit : c.kernel.task? tid with
    | none => simp only [hit,Option.bind_none] at ran; cases ran; exact state
    | some t =>
      simp only [hit,Option.bind_some] at ran
      cases work : t.exitWork with
      | none => rw [work] at ran; cases ran; exact state
      | some w =>
        rw [work] at ran; dsimp only at ran
        split at ran
        · obtain ⟨_,_,set,ran⟩ := run_bind_ok ran
          cases set
          obtain ⟨_,_,one,tail⟩ := run_bind_ok ran
          cases tail
          exact (frame c state hit work).1 one
        · cases ran; exact state
  · intro c a n rem state bad
    unfold advanceIf at bad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad
    cases hit : c.kernel.task? tid with
    | none => simp only [hit,Option.bind_none] at bad; cases bad
    | some t =>
      simp only [hit,Option.bind_some] at bad
      cases work : t.exitWork with
      | none => rw [work] at bad; cases bad
      | some w =>
        rw [work] at bad; dsimp only at bad
        split at bad
        · rcases KWalk.run_bind_error bad with impossible | ⟨_,_,set,rest⟩
          · cases impossible
          · cases set
            rcases KWalk.run_bind_error rest with failed | ⟨_,_,_,tail⟩
            · exact (frame c state hit work).2 failed
            · cases tail
        · cases bad

/-- Each selected exit stage accesses only the child's address space. This also
covers the two entry iterations and the case where an earlier iteration retired the child. -/
theorem stages {c : Context} {tid child clear a n rem} (due : List Task.ExitStage)
    (off : tid ≠ pid1) (pk : PrefixData c.kernel) (active : ExitGroupCall.State tid child {c.kernel with current := none}) :
    (Exit.runStages tid due clear).run c ≠ .error (.input (.grewStack 0 a n rem)) := by
  intro bad
  unfold Exit.runStages at bad
  rcases KWalk.run_bind_error bad with failed | ⟨_,_,_,tail⟩
  · exact loop (During tid child) _ _ (fun pred _ => advanceIf tid clear pred)
      (fun _ _ => (advanceIf_frame off).1) (fun _ _ => (advanceIf_frame off).2) ⟨pk,active⟩ failed
  · cases tail

end ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
