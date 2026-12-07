import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Step

/-! # Boot ledger: the shared interface of the socket-group call steps

`CarriedOutcome chain h s d u es entry` is what one accepted edge `⟨s, d, u, es⟩` leaves while PID 1
carries the call `entry` issued in the wrapper entered by `chain`: the only-task and monitor
facts, the empty session stream, the RET row of a completed call (`done`), and the saved row of a
call still carried (`kept`). `bootState_of_outcome` assembles `BootState` at the target from it,
using the non-PID-1 frame (`Census.nonPid1Frame_step`): every visible context of the target is a
completion of the carried entry (PID 1 carried a call at the source, so it showed no context), and
every call it carries is that same entry. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- What an edge leaves while PID 1 carries `entry`, issued in the wrapper of `chain`. -/
structure CarriedOutcome (chain : List Nat) (h : List Edge) (s : KernelState) (d : Decision)
    (u : KernelState) (es : List Event) (entry : SyscallEntry) : Prop where
  only : LinuxUserProofs.VM.OnlyTask u pid1
  phase : (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .attest
  session : rawAt installed (h ++ [⟨s, d, u, es⟩]) = rawAt installed h
  done : ∀ v, Control.scrubContext u = some (entry.complete v) →
    wrapperRow chain .running (h ++ [⟨s, d, u, es⟩]) u (entry.complete v)
  pending : ∀ task, u.external.task? pid1 = some task → task.phase = .syscall entry →
    wrapperRow chain (.inCall false) (h ++ [⟨s, d, u, es⟩]) u (Pid1Prov.savedIssueContext entry)
  blocked : ∀ task wait, u.external.task? pid1 = some task → task.phase = .blocked entry wait →
    wrapperRow chain (.inCall true) (h ++ [⟨s, d, u, es⟩]) u (Pid1Prov.savedIssueContext entry)

/-- Inside a socket-group wrapper the boot row is the wrapper row. -/
theorem bootRow_socket {h s mode ctx} (c : callers h ∈ socketChains) :
    bootRow h s mode ctx = wrapperRow (callers h) mode h s ctx := by
  unfold bootRow
  generalize callers h = l at c ⊢
  simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false] at c
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One phase carries at most one entry. -/
theorem Carries.unique {phase : Task.Phase} {a b : SyscallEntry} (ca : Coverage.Carries phase a)
    (cb : Coverage.Carries phase b) : a = b := by
  rcases ca with rfl | ⟨w, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases cb with eq | ⟨w', eq⟩ | ⟨k', eq⟩ <;> cases eq <;> rfl

/-- A carrying PID 1 shows no context. -/
theorem scrub_none_of_carries {s : KernelState} {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  rcases carries with ph | ⟨w, ph⟩ | ⟨k, ph⟩ <;>
    simp [Control.scrubContext, found, ph, bind, Option.bind]

/-- The saved rows of the carried entry at the source, by phase. -/
theorem saved_rows {h s task entry} (st : BootState h s) (c : callers h ∈ socketChains)
    (found : s.external.task? pid1 = some task) :
    (task.phase = .syscall entry →
      wrapperRow (callers h) (.inCall false) h s (Pid1Prov.savedIssueContext entry)) ∧
    (∀ wait, task.phase = .blocked entry wait →
      wrapperRow (callers h) (.inCall true) h s (Pid1Prov.savedIssueContext entry)) := by
  obtain ⟨_, sys, blk, _⟩ := st.rows.2 task found
  exact ⟨fun ph => (bootRow_socket c).mp (sys entry ph),
    fun wait ph => (bootRow_socket c).mp (blk entry wait ph)⟩

/-- **Assembly.** `BootState` at the target from the outcome of the carried call. -/
theorem bootState_of_outcome {h s w d u es task entry} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s) (target : MachineInv u) (st : BootState h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (c : callers h ∈ socketChains)
    (quiet : (Contracts.Reply.rxc installed ⟨s,d,u,es⟩).getD .empty = .empty)
    (out : CarriedOutcome (callers h) h s d u es entry) :
    BootState (h ++ [⟨s, d, u, es⟩]) u := by
  have frame := (Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv parts.machine step notOwn).1
  have callersEq : callers (h ++ [⟨s, d, u, es⟩]) = callers h := by
    unfold callers
    rw [Sub.Pid1Table.stack_kept h notOwn]
  have c' : callers (h ++ [⟨s, d, u, es⟩]) ∈ socketChains := callersEq ▸ c
  have row : ∀ mode ctx, wrapperRow (callers h) mode (h ++ [⟨s, d, u, es⟩]) u ctx →
      bootRow (h ++ [⟨s, d, u, es⟩]) u mode ctx := by
    intro mode ctx r
    rw [bootRow_socket c', callersEq]
    exact r
  have sourceNone := scrub_none_of_carries found carries
  -- every visible target context completes `entry`
  have visible : ∀ ctx, Control.scrubContext u = some ctx →
      bootRow (h ++ [⟨s, d, u, es⟩]) u .running ctx := by
    intro ctx shown
    rcases frame.visible ctx shown with prev | ⟨old, entry', v, was, carried, rfl⟩
    · rw [sourceNone] at prev
      cases prev
    · obtain rfl : old = task := Option.some.inj (was.symm.trans found)
      obtain rfl := Carries.unique carried carries
      exact row _ _ (out.done v shown)
  refine BootState.of_rows out.only out.phase ⟨fun sel => visible _ (Control.activeContext sel.1 sel.2),
    fun task' found' => ⟨fun ctx ph => visible ctx (Sub.Pid1Stack.scrub_of_parked found' ph),
      fun entry' ph => ?_, fun entry' wait ph => ?_, fun entry' code ph => ?_⟩⟩
    (out.session.trans st.session) (InputBuffer.pending_snoc st.pending quiet)
  · obtain ⟨old, was, carried⟩ := frame.carries task' entry' found' (.inl ph)
    obtain rfl : old = task := Option.some.inj (was.symm.trans found)
    obtain rfl := Carries.unique carried carries
    exact row _ _ (out.pending task' found' ph)
  · obtain ⟨old, was, carried⟩ := frame.carries task' entry' found' (.inr (.inl ⟨wait, ph⟩))
    obtain rfl : old = task := Option.some.inj (was.symm.trans found)
    obtain rfl := Carries.unique carried carries
    exact row _ _ (out.blocked task' wait found' ph)
  · have saved := target.pid1Ctx.2 task' found'
    rw [ph] at saved
    exact saved.elim

end ProvableZdr.Gate.Proof.Boot

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The hypotheses of `carried_step_socket`, bundled for the per-call lemmas. -/
structure Carried (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) (u : KernelState)
    (es : List Event) (task : Task) (entry : SyscallEntry) : Prop where
  inv : Invariant installed h s w
  parts : Sub.Kept.Parts h s
  past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before
  target : MachineInv u
  st : BootState h s
  site : siteAt h s = .boot
  enterU : enterSite u = none
  step : Engine.step P s d = .next u es
  notOwn : ∀ i, d = .run i → ¬ Control.selected s
  found : s.external.task? pid1 = some task
  carries : Coverage.Carries task.phase entry
  transfers : PriorTransfers h

end ProvableZdr.Gate.Proof.Boot
