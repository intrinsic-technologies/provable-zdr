import ProvableZdr.Llama2c.Musl.Stdio.OpenKernel

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenCpu
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

variable {α β : Type}

/-- Changing the syscall CPU information preserves the parser's result and
changes only that same field in a successful final context. -/
def Stable (f : SysM α) := ∀ (c : Syscalls.Context) (cpu : CpuInfo), f.run {c with cpu} =
  (f.run c).map (fun x => (x.1,{x.2 with cpu}))

theorem pure_ (a : α) : Stable (pure a) := fun _ _ => rfl
theorem throw_ (e : Stop) : Stable (throw e : SysM α) := fun _ _ => rfl
theorem answer : Stable readAnswer := by
  rintro ⟨k,ans,ev,g,cpu⟩ cpu'; cases ans <;> rfl

theorem peekAnswer : Stable peekAnswer? := fun _ _ => rfl

theorem bind_ {f : SysM α} {g : α → SysM β} (first : Stable f) (rest : ∀ x, Stable (g x)) : Stable (f >>= g) := by
  intro c cpu
  rw [StateT.run_bind,StateT.run_bind,first]
  cases h : f.run c with
  | error err => rfl
  | ok y => exact rest y.1 y.2 cpu

theorem peek {g : Syscalls.Context → SysM α}
    (independent : ∀ c cpu, g {c with cpu}=g c) (h : ∀ c, Stable (g c)) : Stable (get >>= g) := by
  intro c cpu
  change (g {c with cpu}).run {c with cpu}=_
  rw [independent]; exact h c c cpu

theorem tag : Stable Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  repeat' first | exact pure_ _ | exact throw_ _ | exact answer | (refine bind_ ?_ fun _ => ?_) | dsimp only | split

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem choice (k : KernelData) (r : Open.Resources) (q : Open.Request) : Stable (Open.Choice.read k r q) := by
  unfold Open.Choice.read
  run_tac Lean.Elab.Tactic.withMainContext do
    for suffix in ["decodeAfterLookup","decodeTruncationFailure","reservation"] do
      let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Open 0) "LinuxUser"
      let n := ["Syscalls","Files","Open","Choice",suffix].foldl Lean.Name.str n
      Lean.Elab.Tactic.evalTactic (← `(tactic| try unfold $(Lean.mkIdent n)))
  repeat' first
    | exact pure_ _
    | exact throw_ _
    | exact answer
    | exact peekAnswer
    | exact tag
    | (run_tac
         let target ← Lean.Elab.Tactic.getMainTarget
         let body := target.getAppArgs.back!
         let args := body.getAppArgs
         unless body.isAppOf ``Bind.bind && args.size ≥ 2 && (args[args.size-2]!).isAppOf ``get do
           throwError "expected context read"
       refine peek (fun _ _ => rfl) fun _ => ?_)
    | (refine bind_ ?_ fun _ => ?_)
    | dsimp only
    | split

end ProvableZdr.Llama2c.Musl.Stdio.OpenCpu
