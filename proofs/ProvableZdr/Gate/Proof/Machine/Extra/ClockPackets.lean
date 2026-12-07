import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Syscalls

/-- PID 1's uniquely measured clock wrapper saves the monotonic clock and its 16-byte buffer. -/
private theorem clockArguments {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 228) :
    Time.ClockGettime.Arguments.decode (Engine.syscallArguments call.entry.context) = ⟨1,0x447bb0⟩ := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, ret, regs, _⟩ := src.machine.pid1Ctx.pending found phase
  have unique : ∀ row ∈ Coverage.syscallRows, row.2 = 228 → row.1 = 0x400328 := by decide +kernel
  have site : pc = (0x400328 : BitVec 64) :=
    BitVec.eq_of_toNat_eq (unique _ regs.row (by rw [nr]; rfl))
  obtain ⟨one,ptr⟩ := Pid1Prov.savedClockArguments inv src ⟨_,found,.inl phase⟩ (by rw [ret,site]; rfl)
  simp [Time.ClockGettime.Arguments.decode, one, ptr]

/-- The measured clock copy consumes one validated timestamp and copy reply. Its raw
failures are input errors. A successful copy leaves the same PID-1 row pending. -/
theorem pid1_clock_packets {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 228)
    (answers : List Answer) :
    (∃ err, Syscalls.execute s.external 228 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ Syscalls.execute s.external 228 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r := by
  have which : catalog.lookup 228 = some (Handler.returning fun a =>
      growingStacks (Time.ClockGettime.execute (.decode a))) := rfl
  simp only [Syscalls.execute, which, Handler.returning, clockArguments inv src call nr]
  obtain ⟨space,vm,acc,past⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
    ProvableZdr.Gate.Proof.Launch.clock_buf_accessible) inv
  let ctx : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let atEntry := {ctx with failedGrowths := some []}
  let handler := Time.ClockGettime.execute ⟨1,0x447bb0⟩
  have facts := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
    ProvableZdr.Gate.Proof.Launch.clock_body_outcome) (call := call) inv vm acc past atEntry rfl rfl
  have single := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
    ProvableZdr.Gate.Proof.Launch.growingStacks_single_step) handler ctx (by
      intro err rejected sp st cnt rem
      rcases facts.1 err rejected with rfl | rfl <;> intro different <;> cases different)
  let wrapped := Outcome.returns <$> growingStacks handler
  change (∃ err, runOutcome _ _ (withDriverReleaseOnReturn wrapped) _ = .error (.input err)) ∨ _
  cases raw : handler.run atEntry with
  | error err =>
    have rejected : wrapped.run ctx = .error err := by
      simp only [wrapped, StateT.run_map, single.1 err raw]; rfl
    have refused := runOutcome_release_error _ _ wrapped _ rejected
    rcases facts.1 err raw with rfl | rfl <;> exact .inl ⟨_, refused⟩
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    have mapped : wrapped.run ctx = .ok (.returns v, {mid with failedGrowths := ctx.failedGrowths}) := by
      simp only [wrapped, StateT.run_map, single.2 v mid raw]; rfl
    obtain ⟨normal,_,tm,bs,back,_,_,same⟩ := facts.2 _ _ raw
    obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
    have row : mid.kernel.task? pid1 = some call.task := by rw [same]; exact found
    have selected : mid.kernel.current = some pid1 := by rw [same]; exact cur
    have clean : NoKvm mid.kernel := ⟨by rw [same]; exact src.machine.pid1.noKvm.files,
      by rw [same]; exact src.machine.pid1.noKvm.vms⟩
    have present : mid.kernel.currentTask?.isSome = true := by
      simp [KernelData.currentTask?, selected, row]
    have released := withDriverReleaseOnReturn_run_returns wrapped ctx _ v mapped clean.allKvmReferenced present
    simp only [StateT.run] at released
    cases trailing : mid.answers.isEmpty
    · left
      refine ⟨.extra, ?_⟩
      simp only [runOutcome, StateT.run]
      change (withDriverReleaseOnReturn wrapped ctx >>= _) = _
      rw [released]
      simp [trailing, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · right
      obtain ⟨next, atNext, task, _⟩ := pendingSyscall?_of selected row phase
      refine ⟨⟨.returns v, mid.kernel, mid.events⟩, ⟨by rcases normal with rfl | rfl <;> decide, next, atNext,
        task ▸ src.machine.pid1.pid1Quiet.not_pending found, task ▸ src.extra.prefixRest.noNotify _ _ found⟩, ?_⟩
      change (withDriverReleaseOnReturn wrapped ctx >>= _) = _
      rw [released]
      simp [trailing, bind, Except.bind, pure, Except.pure]

end ProvableZdr.Gate.Proof.Extra.KernelStop
