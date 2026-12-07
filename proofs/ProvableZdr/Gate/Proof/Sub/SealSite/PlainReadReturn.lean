import ProvableZdr.Gate.Proof.Sub.SealSite.PlainJoinPhase
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRetry

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept

/-- The two CALLs that read the child's output pipe. -/
def OutputCaller (h : List Edge) : Prop :=
  [0x403954] <+: callSites h ∨ [0x405781] <+: callSites h

/-- The last arrival at the read wrapper's RET records exactly the selected return value.
The caller is the same at completion and every edge after completion leaves PID 1's calls quiet. -/
theorem outputReturn_completion_stack (source : ReachedSource) (returns : CallReturns)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4000d0) :
    ∃ pre e idle w0 w1 c, h = pre ++ e :: idle ∧
      Invariant installed pre e.before w0 ∧ Invariant installed (pre ++ [e]) e.after w1 ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ callSites h = callSites pre ∧
      e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ c.result = some (s.regValue .rax).toInt ∧
      (∀ x ∈ idle, ∀ c', x.call = some c' → c'.tid ≠ pid1) := by
  have parts : PartsOfInv := fun i => parts_of_source source i
  have cap := Control.activeContext sel.1 sel.2
  have pos : parentAt s 0x4000d0 := ⟨_, cap, ip⟩
  obtain ⟨pre, e, idle, w0, split, before, step, arrived, changed, quiet, _⟩ :=
    last_arrival inv (by decide) pos
  have mi := (parts before).machine
  have peer : parentInstruction e = none := by
    cases who : parentInstruction e with
    | none => rfl
    | some pc =>
      obtain ⟨i, dec, selected, _⟩ := parentInstruction_source who
      rw [dec] at step
      exact (own_not_at (target := 0x4000d0) parts (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) before selected step arrived).elim
  have hidden : Control.scrubContext e.before = none := by
    cases old : Control.scrubContext e.before with
    | none => rfl
    | some ctx =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed before mi step peer old
      obtain ⟨ctx', shown, rip⟩ := arrived
      rw [keep] at shown
      cases shown
      exact (changed ⟨peer, _, old, rip⟩).elim
  obtain ⟨task, entry, found, carries, ret⟩ := hidden_install before mi step hidden arrived
  obtain ⟨ctx, shown, _⟩ := arrived
  obtain ⟨c, call, tid⟩ := returns before step found carries shown
  obtain ⟨nr, _, result⟩ := call_entry (e := e) call tid found carries
  obtain ⟨pc, cont, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have issue : pc = 0x4000ce := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (cont.symm.trans ret)
    change pc + 2 - 2 = (0x4000d0 : BitVec 64) - 2 at eq
    rw [BitVec.add_sub_cancel] at eq
    exact eq.trans (by decide)
  have readRow : Coverage.syscallRows.all (fun row => row.1 != 0x4000ce || row.2 == 0) = true := by
    decide +kernel
  have zero := List.all_eq_true.mp readRow _ regs.row
  rw [issue] at zero
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x member
    obtain ⟨none_, ⟨v, live, _⟩, _⟩ := quiet x member
    obtain ⟨a, b, cut⟩ := List.append_of_mem member
    obtain ⟨_, ix⟩ := inv_split inv (show h = (pre ++ e :: a) ++ x :: b by simp [split, cut])
    have stepX := reached_edge inv.reached x (by rw [split]; simp [member])
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed ix (parts ix).machine stepX none_ live, live]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := e)
    (show Reached installed ((pre ++ [e]) ++ idle) s by simpa [split] using inv.reached) peers
  rw [shown, cap] at same
  rw [callValue_shown shown, ← Option.some.inj same] at result
  have stack : callStack h = callStack pre := by
    rw [split]
    apply callStack_keep
    intro x member
    rcases List.mem_cons.mp member with rfl | m
    · exact peer
    · exact (quiet x m).1
  obtain ⟨_, ⟨w1, after⟩⟩ := inv_around inv split
  refine ⟨pre, e, idle, w0, w1, c, split, before, after, step, ?_, call, tid, ?_, result, ?_⟩
  · simp only [callSites, stack]
  · rw [nr]; simpa using zero
  · intro x mem c' record
    obtain ⟨_, ⟨_, visible, _⟩, _⟩ := quiet x mem
    exact no_call_of_shown visible record

theorem outputReturn_completion (source : ReachedSource) (returns : CallReturns)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4000d0) (caller : OutputCaller h) :
    ∃ pre e idle w0 w1 c, h = pre ++ e :: idle ∧
      Invariant installed pre e.before w0 ∧ Invariant installed (pre ++ [e]) e.after w1 ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ OutputCaller pre ∧
      e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ c.result = some (s.regValue .rax).toInt ∧
      (∀ x ∈ idle, ∀ c', x.call = some c' → c'.tid ≠ pid1) := by
  obtain ⟨pre,e,idle,w0,w1,c,split,before,after,run,stack,call,pid,nr,result,quiet⟩ :=
    outputReturn_completion_stack source returns inv sel ip
  exact ⟨pre,e,idle,w0,w1,c,split,before,after,run,by simpa only [OutputCaller,← stack] using caller,
    call,pid,nr,result,quiet⟩

/-- The waiting phase on the edge reporting EOF suffices at the read RET. -/
theorem waitingAtOutputReturn_of_completion (source : ReachedSource) (returns : CallReturns)
    (eof : ∀ {pre e w0 w1 c}, Invariant installed pre e.before w0 →
      Invariant installed (pre ++ [e]) e.after w1 →
      Engine.step P e.before e.decision = .next e.after e.events → OutputCaller pre →
      e.call = some c → c.tid = pid1 → c.nr = 0 → c.result = some 0 →
      ∃ keys j r f, W keys j r f (monAt installed (pre ++ [e]))) : WaitingAtOutputReturn := by
  intro h s w inv sel ip caller zero
  obtain ⟨pre, e, idle, _, _, c, split, before, after, step, atCall, seen, pid, nr, res, rest⟩ :=
    outputReturn_completion source returns inv sel ip caller
  rw [zero] at res
  obtain ⟨keys, j, r, f, wm⟩ := eof before after step atCall seen pid nr res
  have kept := waiting_along idle (pre ++ [e]) wm
    (fun x mx c' call who => (rest x mx c' call who).elim)
  exact ⟨keys, j, r, f, by simpa [split] using kept⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
