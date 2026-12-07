import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.Child

/-! A fact about PID 1's visible context `ctx` that holds right after PID 1's last instruction
(or at boot) and is kept by every later edge that is not a PID-1 instruction holds at the end of
the history. A visible context that is not a `SYSCALL` return can only have been left by the last
PID-1 instruction, since an idle edge keeps a visible context (`Census.idle_keeps_scrub`) and
installs a hidden one only at a `SYSCALL` return (`hiddenContextInstall`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser CallSetup

/-- On an idle edge into a visible non-return context, that context was already visible. -/
theorem idle_visible_before {h s w d u es ctx} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (idle : parentInstruction ⟨s,d,u,es⟩ = none)
    (away : ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2)
    (shown : Control.scrubContext u = some ctx) : Control.scrubContext s = some ctx := by
  cases old : Control.scrubContext s with
  | some prior =>
    have kept := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv mi step idle old
    rw [kept] at shown
    exact congrArg some (Option.some.inj shown)
  | none =>
    obtain ⟨pc, listed, ret⟩ := hiddenContextInstall (e := ⟨s,d,u,es⟩) inv mi step old shown
    exact (away pc listed ret).elim

/-- Carry a fact over the idle suffix after PID 1's last instruction. -/
theorem carry_visible {Q : List Edge → KernelState → Prop} {ctx : Machine.ThreadContext}
    (away : ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2)
    (start : ∀ {g t w'}, Invariant installed g t w' → MachineInv t → Control.scrubContext t = some ctx →
      (g = [] ∨ ∃ g' x, g = g' ++ [x] ∧ x.after = t ∧ parentInstruction x ≠ none) → Q g t)
    (idle : ∀ {g x w'}, Invariant installed g x.before w' → MachineInv x.before →
      Engine.step P x.before x.decision = .next x.after x.events → parentInstruction x = none →
      Control.scrubContext x.before = some ctx → Q g x.before → Q (g ++ [x]) x.after)
    {h s w} (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before)
    (mi : MachineInv s) (shown : Control.scrubContext s = some ctx) : Q h s := by
  suffices ∀ {g t}, Reached installed g t → ∀ {w'}, Invariant installed g t w' →
      (∀ e ∈ g, MachineInv e.before) → MachineInv t → Control.scrubContext t = some ctx → Q g t from
    this inv.reached inv machines mi shown
  intro g t reach
  induction reach with
  | boot _ _ => intro _ inv' _ mi' sc; exact start inv' mi' sc (.inl rfl)
  | @snoc pre state d u es _ accepted ih =>
    intro w' inv' machines' mi' sc
    let x : Edge := ⟨state, d, u, es⟩
    by_cases quiet : parentInstruction x = none
    · obtain ⟨prior, snap⟩ := inv'.prefix pre.length x (by simp [x])
      have source : Invariant installed pre state prior := by simpa [x] using snap
      have mi0 : MachineInv state := machines' x (by simp [x])
      have sc0 : Control.scrubContext state = some ctx :=
        idle_visible_before source mi0 accepted quiet away sc
      have q := ih source (fun e m => machines' e (List.mem_append_left _ m)) mi0 sc0
      exact idle (x := x) source mi0 accepted quiet sc0 q
    · exact start inv' mi' sc (.inr ⟨pre, x, rfl, rfl, quiet⟩)

/-- An idle edge from a visible PID-1 context keeps every PID-1 BSS byte and `PrefixData`
(`avoidRel_nonPid1Run` with no excluded address): it is not a PID-1 run, and a visible context
has neither a pending PID-1 call nor a blocked PID 1. -/
theorem idle_avoid {s u : KernelState} {d es ctx}
    (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (idle : parentInstruction ⟨s,d,u,es⟩ = none)
    (shown : Control.scrubContext s = some ctx) :
    AvoidRel (fun _ => True) s.external u.external ∧ NoKvmDevice u.external := by
  refine avoidRel_nonPid1Run pk noKvm mi ?_ ?_ ?_ step
  · rintro i rfl sel
    have hpi : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
      simp [parentInstruction, sel.1, sel.2]
    rw [idle] at hpi; cases hpi
  · intro answers call _ _ _
    exfalso
    obtain ⟨_, hf, hph⟩ := pendingSyscall_lookup call
    simp [Control.scrubContext, hf, hph, bind, Option.bind] at shown
  · intro answers task entry wait _ ht hph
    exfalso
    simp [Control.scrubContext, ht, hph, bind, Option.bind] at shown

/-- Copy of the private `scrubContext_phase` (PrefixFromInv.lean). -/
theorem scrub_phase {s : KernelState} {ctx : Machine.ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    ∃ t, s.external.task? pid1 = some t ∧ (t.phase = .user ∨ t.phase = .parked ctx) := by
  cases h : s.external.task? pid1 with
  | none => simp [Control.scrubContext, h] at shown
  | some t =>
    cases ph : t.phase with
    | user => exact ⟨t, rfl, .inl ph⟩
    | parked held =>
      have eq : held = ctx := by simpa [Control.scrubContext, h, ph, bind, Option.bind, pure] using shown
      exact ⟨t, rfl, .inr (eq ▸ ph)⟩
    | _ => simp [Control.scrubContext, h, ph, bind, Option.bind] at shown

/-- An edge from a visible PID-1 context completes no PID-1 call: PID 1 has neither a pending
call nor a blocked one. -/
theorem visible_peer {e : Edge} {ctx} (shown : Control.scrubContext e.before = some ctx) :
    ∀ c, e.call = some c → c.tid ≠ pid1 := by
  obtain ⟨t, ht, hph⟩ := scrub_phase shown
  rintro c hc hpid
  rcases e with ⟨s, d, u, es⟩
  cases d with
  | reply answers =>
    simp only [Edge.call, bind, Option.bind] at hc
    cases hcur : s.external.current with
    | none => simp [hcur] at hc
    | some tid =>
      cases hp : s.external.pendingSyscall? tid with
      | none => simp [hcur, hp] at hc
      | some call =>
        have tideq : tid = c.tid := by
          simp [hcur, hp] at hc; rw [← hc]
        rw [← tideq] at hpid; subst hpid
        obtain ⟨_, hf, hsys⟩ := pendingSyscall_lookup call
        cases Option.some.inj (ht.symm.trans hf)
        rcases hph with h | h <;> rw [h] at hsys <;> cases hsys
  | resume tid answers =>
    simp only [Edge.call, bind, Option.bind] at hc
    cases hf : s.external.task? tid with
    | none => simp [hf] at hc
    | some task =>
      cases hb : task.phase with
      | blocked entry wait =>
        have tideq : tid = c.tid := by
          simp [hf, hb] at hc; rw [← hc]
        rw [← tideq] at hpid; subst hpid
        cases Option.some.inj (ht.symm.trans hf)
        rcases hph with h | h <;> rw [h] at hb <;> cases hb
      | _ => simp [hf, hb] at hc
  | _ => simp [Edge.call, bind, Option.bind] at hc

end ProvableZdr.Gate.Proof.Cut
