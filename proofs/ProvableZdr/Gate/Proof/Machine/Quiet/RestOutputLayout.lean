import ProvableZdr.Gate.Proof.Machine.Quiet.RestOutputStorage

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem returning_output {k : KernelData} {nr raw answers cpu r} {op : RawArguments → SysM (BitVec 64)}
    (pk : PrefixData k) (cur : k.current = some pid1)
    (route : catalog.lookup nr = some (Handler.returning (fun args => growingStacks (op args))))
    (walk : KCur.Action (fun _ => False) (some pid1) (op raw))
    (body : ∀ {base}, Proof.Files.WriteActions.KernelKeeps (OutputStorage base) (op raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ImageStorage k r.kernel := by
  obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  obtain ⟨_,actual,_⟩ := Walk.returning_run wrapped
  have frame := ImageStorage.growing_at (op := op raw) (some pid1) cur walk.grew
    (fun pk selected run => by
      have final := body (OutputStorage.start pk selected) run
      exact ⟨final.image,final.free⟩) pk actual
  exact (release frame.2) ▸ frame.1

/-- The three value-returning copy handlers can change writable data, task
accounting, or descriptors. None of them can leave a retryable wait. -/
theorem output_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (numbers : c.nr ∈ [228,293,318]) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    obtain ⟨ref,_,_,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    have cur : s.external.current = some pid1 := ref.selected.trans (congrArg some pid)
    have pk := src.extra.prefixData src.machine
    simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers
    rcases numbers with nr | nr | nr <;> rw [nr] at ran
    · apply returning_output (op := fun a => Time.ClockGettime.execute (.decode a)) pk cur rfl _ _ ran
      · exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA ProvableZdr.Gate.Proof.PrefixSyscalls.clockBody_cur)
          _ _ _ (.inr (fun _ _ => id))
      · exact fun {_} => OutputStorage.clock _
    · apply returning_output (op := fun a => Pipe.create a.arg1 (a.arg2.setWidth 32)) pk cur rfl _ _ ran
      · exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA ProvableZdr.Gate.Proof.PrefixSyscalls.pipeBody_cur)
          _ _ _ _ (.inr (fun _ _ => id))
      · exact fun {_} => OutputStorage.pipe _ _
    · apply returning_output (op := fun a => Getrandom.execute (.decode a)) pk cur rfl _ _ ran
      · exact (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA ProvableZdr.Gate.Proof.PrefixSyscalls.getrandomBody_cur)
          _ _ _ (.inr (fun _ _ => id))
      · exact fun {_} => OutputStorage.random _
  · obtain ⟨_,t,en,reason,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat) (src.extra.stop.pid1_blocked_number (pid ▸ found) blocked)
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    have apart : ∀ n ∈ ([0,1,20,34,42,61,230] : List Nat), n ∉ ([228,293,318] : List Nat) := by decide
    exact (apart _ allowed (num ▸ numbers)).elim

end ProvableZdr.Gate.Proof.QuietRest
