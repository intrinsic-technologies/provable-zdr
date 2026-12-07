import LinuxUser.Syscalls
import ProvableZdr.Gate.Contracts.Launch.Fork

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls

private theorem bind_ok {α β : Type} {m : SysM α} {k : α → SysM β} {c u : Context} {value : β}
    (h : (m >>= k).run c = .ok (value,u)) :
    ∃ a mid, m.run c = .ok (a,mid) ∧ (k a).run mid = .ok (value,u) := by
  change ((m.run c).bind fun x => (k x.1).run x.2) = _ at h
  cases run : m.run c with
  | error e => simp [run, Except.bind] at h
  | ok pair => exact ⟨pair.1,pair.2,by simp,by simpa [run, Except.bind] using h⟩

private theorem release_value {body : SysM Outcome} {c u : Context} {out : Outcome}
    (h : (withDriverReleaseOnReturn body).run c = .ok (out,u)) :
    ∃ mid, body.run c = .ok (out,mid) := by
  unfold withDriverReleaseOnReturn at h
  obtain ⟨ret,mid,ran,next⟩ := bind_ok h
  split at next
  · obtain ⟨_,_,_,tail⟩ := bind_ok next
    obtain ⟨_,last,_,pureRet⟩ := bind_ok tail
    have same := congrArg Prod.fst (Except.ok.inj pureRet)
    dsimp only at same
    rw [← same]
    exact ⟨mid,ran⟩
  · change Except.ok (ε := Stop) (ret,mid) = .ok (out,u) at next
    have same := congrArg Prod.fst (Except.ok.inj next)
    dsimp only at same
    rw [← same]
    exact ⟨mid,ran⟩

private theorem outcome_ok {k : KernelData} {ans : List Answer} {cpu : CpuInfo} {body : SysM Outcome} {r : Result}
    (h : runOutcome k ans body cpu = .ok r) :
    ∃ last, body.run {kernel := k, answers := ans, cpu} = .ok (r.outcome,last) := by
  cases run : body.run {kernel := k, answers := ans, cpu} with
  | error e => simp [runOutcome, run, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨out,last⟩
    cases left : last.answers.isEmpty <;> simp [runOutcome, run, left, bind, Except.bind,
      pure, Except.pure, throw] at h
    subst r
    exact ⟨last, rfl⟩

/-- Recover the raw fork execution for the same kernel and answers as dispatch. -/
theorem fork_syscall_execution {k : KernelData} {args : RawArguments} {answers : List Answer}
    {cpu : CpuInfo} {r : Result} (ran : Syscalls.execute k 57 args answers cpu = .ok r) :
    ∃ value : BitVec 64, r.outcome = .returns value ∧
      ∃ mid, Fork.execute.run {kernel := k, answers, cpu} = .ok (value,mid) := by
  have site : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
  unfold Syscalls.execute at ran
  rw [site] at ran
  obtain ⟨_,checked⟩ := outcome_ok ran
  obtain ⟨last,completed⟩ := release_value checked
  let begin : Context := {kernel := k, answers, cpu}
  change (Outcome.returns <$> Fork.execute).run begin = .ok (r.outcome,last) at completed
  cases raw : Fork.execute.run begin with
  | error e =>
    change (Fork.execute begin).map (fun x => (Outcome.returns x.1, x.2)) = _ at completed
    simp only [StateT.run] at raw
    simp [raw, Except.map] at completed
  | ok pair =>
    rcases pair with ⟨v,mid⟩
    change (Fork.execute begin).map (fun x => (Outcome.returns x.1, x.2)) = _ at completed
    simp only [StateT.run] at raw
    simp [raw, Except.map] at completed
    exact ⟨v, completed.1.symm, mid, rfl⟩

/-- Recover the catalog handler before the post-return driver release. -/
theorem catalog_body_run {k : KernelData} {raw : RawArguments} {ans cpu num handler r}
    (known : catalog.lookup num = some handler)
    (ran : Syscalls.execute k num raw ans cpu = .ok r) :
    ∃ last, (handler raw).run {kernel := k, answers := ans, cpu} = .ok (r.outcome,last) := by
  unfold Syscalls.execute at ran
  rw [known] at ran
  obtain ⟨_,outer⟩ := outcome_ok ran
  exact release_value outer

/-- Passing through syscall dispatch, driver release, and the answer-consumption
check preserves the fork handler’s return and its signed bounds. -/
theorem fork_syscall_result {k : KernelData} {args : RawArguments} {answers : List Answer}
    {cpu : CpuInfo} {r : Result} (ran : Syscalls.execute k 57 args answers cpu = .ok r) :
    ∃ value : BitVec 64, r.outcome = .returns value ∧
      (value.toInt < 0 ∨ (1 < value.toInt ∧ value.toInt < pidMaxLimit)) := by
  obtain ⟨v,ret,mid,ran⟩ := fork_syscall_execution ran
  exact ⟨v,ret,fork_result_bounds _ mid v ran⟩

/-- The catalog entry for 62 and driver release preserve the actual kill
outcome, for both a live send and an already terminated child. -/
theorem kill_syscall_handler {k : KernelData} {raw : RawArguments} {answers : List Answer}
    {cpu : CpuInfo} {r : Result} (ran : Syscalls.execute k 62 raw answers cpu = .ok r) :
    ∃ last, (Kill.execute raw).run {kernel := k, answers, cpu} = .ok (r.outcome, last) := by
  have site : catalog.lookup (62 : BitVec 64) = some Kill.execute := rfl
  unfold Syscalls.execute at ran
  rw [site] at ran
  obtain ⟨_, checked⟩ := outcome_ok ran
  exact release_value checked

end ProvableZdr.Gate.Proof
