import ProvableZdr.Gate.Contracts.Sink.WaitMemory
import ProvableZdr.Gate.Contracts.Sink.ViewMemory

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

private theorem choose_child {α} {v : WaitView} (k : KernelData) (pidOf : α → ProcessId) (first : α) (rest : List α) :
    KeepsView v k (selectChild pidOf first rest) := by
  unfold selectChild
  split
  · apply KeepsView.ret
  apply KeepsView.bind (KeepsView.reply k); intro answer
  cases answer <;> dsimp only <;> try apply KeepsView.stop
  split <;> first | apply KeepsView.ret | apply KeepsView.stop

/-- The wait4 entry and resume both call the model's private doWait. This
tactic proves its common body after the public entry point has been unfolded. -/
local macro "frame_wait_body " v:term:max k:term:max usage:term:max : tactic => `(tactic| (
  apply KeepsView.bind (KeepsView.read_task $k)
  intro caller
  apply KeepsView.get
  intro c src
  dsimp only
  split
  · repeat' first | apply KeepsView.ret | apply KeepsView.blocking | split
  · apply KeepsView.bind (choose_child $k _ _ _)
    rintro ⟨pid, proc, st⟩
    apply KeepsView.bind
    · let counter : SysM (BitVec 64) := do
        let .value n ← readAnswer | throw (.input .invalid)
        if n ≥ 2^64 then throw (.input .invalid)
        return BitVec.ofNat 64 n
      have safe : KeepsView $v $k counter := by
        unfold counter
        apply KeepsView.bind (KeepsView.reply $k); intro answer
        cases answer <;> dsimp only <;> try apply KeepsView.stop
        split <;> first | apply KeepsView.stop_bind | apply KeepsView.ret
      iterate 9 (apply KeepsView.bind safe; intro)
      apply KeepsView.ret
    intro own
    split
    · apply KeepsView.stop_bind
    · apply KeepsView.bind
      · apply KeepsView.set
        exact (WaitView.reap $v _ _ _ _).trans src
      intro _
      have finish (data : List UInt8) :
          KeepsView $v $k (if $usage != 0 then do
            let wrote ← writeUserBytes $usage data true
            if wrote then pure (.returns (BitVec.ofNat 64 pid.val)) else pure (.returns Errno.EFAULT.result)
            else pure (.returns (BitVec.ofNat 64 pid.val)) : SysM Outcome) := by
        split
        · apply KeepsView.bind (KeepsView.bytes $k _ _ _)
          intro wrote
          split <;> apply KeepsView.ret
        · apply KeepsView.ret
      split
      · apply KeepsView.bind
        · cases st with
          | exited => apply KeepsView.ret
          | killed sig core =>
            cases core
            · apply KeepsView.ret
            · simp only [Prod.fst, Prod.snd]
              generalize known : proc.coreDumped = result
              cases result with
              | some b => apply KeepsView.ret
              | none =>
                apply KeepsView.bind
                · apply KeepsView.bind (KeepsView.reply $k)
                  intro reply
                  cases reply <;> first | apply KeepsView.ret | apply KeepsView.stop
                · intro
                  first
                    | apply KeepsView.ret
                    | (apply KeepsView.bind (KeepsView.ret $k _); intro; apply KeepsView.ret)
        · intro word
          apply KeepsView.bind (KeepsView.scalar _ _ _ _)
          intro ok
          split <;> first | apply KeepsView.ret | apply finish
      · apply finish))

/-- Reaping a matching child and writing its status and usage preserve the pipe
and open-file tables for every wait4 target. -/
theorem wait_resume_tables (k : KernelData) (target : WaitTarget) (status usage : BitVec 64) :
    KeepsTables k (Wait4.resume target status usage) := by
  change KeepsView .tables k _
  unfold Wait4.resume
  frame_wait_body WaitView.tables k usage

/-- Direct wait4 replies include WNOHANG, invalid options and negative-PID
errors. A successful positive-PID or any-child wait reaches the same body
as a resumed wait. -/
theorem wait_entry_view (v : WaitView) (k : KernelData) (raw : RawArguments) :
    KeepsView v k (Wait4.execute raw) := by
  unfold Wait4.execute
  dsimp only
  split
  · apply KeepsView.ret
  split
  · apply KeepsView.ret
  split
  · apply KeepsView.stop_bind
  split
  · simp only [pure_bind]
    frame_wait_body v k raw.arg4
  · split
    · simp only [pure_bind]
      frame_wait_body v k raw.arg4
    · apply KeepsView.stop_bind

end ProvableZdr.Gate.Contracts.Sink
