import ProvableZdr.Gate.Proof.Machine.BlockedReply
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

/-! # Boot ledger: a `read` of a regular file returns

`Returns body`: every run of `body` returns a value (it neither blocks, exits nor restores).
`read_returns`: when every descriptor of the caller's table selects a regular file
(`FileTargets`), a dispatched `read` returns, through every stack-growth retry. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt Transfers

namespace K2a

/-- Every run of `body` returns a value. -/
def Returns (body : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out : Outcome}, body.run ctx = .ok (out, last) → ∃ v, out = .returns v

theorem Returns.bind {α} {a : SysM α} {f : α → SysM Outcome}
    (tail : ∀ x, Returns (f x)) : Returns (a >>= f) := by
  intro ctx last out ran
  obtain ⟨x, _, _, done⟩ := run_bind_ok ran
  exact tail x done

theorem Returns.returns (v : BitVec 64) : Returns (pure (.returns v)) := by
  intro ctx last out ran
  cases ran
  exact ⟨v, rfl⟩

theorem Returns.throws (err : Stop) : Returns (throw err) := by
  intro ctx last out ran
  cases ran

theorem Returns.ite (c : Prop) [Decidable c] (a b : SysM Outcome) (l : Returns a)
    (r : Returns b) : Returns (if c then a else b) := by split <;> assumption

theorem Returns.map_returns (body : SysM (BitVec 64)) : Returns (Outcome.returns <$> body) := by
  intro ctx last out ran
  rw [StateT.run_map] at ran
  cases result : body.run ctx with
  | error stop => rw [result] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [result] at ran
    cases ran
    exact ⟨v, rfl⟩

macro "returns_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;>
  (try dsimp only) <;> first
  | with_reducible apply Returns.returns | with_reducible apply Returns.throws
  | with_reducible apply Returns.map_returns | with_reducible apply Returns.ite
  | with_reducible refine Returns.bind (fun _ => ?_) | split)

open LinuxUser.Syscalls.Files in
theorem file_returns {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space buffer count) : Returns (Read.executeFile d space buffer count) := by
  unfold Read.executeFile
  repeat' returns_step

/-- Every descriptor of the caller's table selects a regular file. -/
def FileTargets (k : KernelData) : Prop :=
  ∀ table fd entry file, k.currentFileTable? = some table →
    table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some file → ∃ x, file.target = .file x

theorem FileTargets.grow {k : KernelData} (targets : FileTargets k) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    FileTargets (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact targets

open LinuxUser.Syscalls.Files in
theorem read_body_returns {ctx last : Context} {out} (args : Read.Arguments)
    (targets : FileTargets ctx.kernel) (ran : (Read.execute args).run ctx = .ok (out, last)) :
    ∃ v, out = .returns v := by
  unfold Read.execute at ran
  have afterState := run_get_bind ran
  dsimp only at afterState
  obtain ⟨table, space, desc, mid, tabled, unchanged, tail⟩ := front afterState
  cases desc with
  | none => exact Returns.returns _ tail
  | some d =>
    obtain ⟨x, target⟩ := targets table d.descriptor d.entry d.openFile tabled d.descriptorPresent
      d.openFilePresent
    obtain ⟨access, m, checked, transfer⟩ := run_bind_ok tail
    cases access with
    | error fail => exact Returns.returns _ transfer
    | ok good =>
      dsimp only at transfer
      unfold FileOperations.read at transfer
      split at transfer <;> first
        | exact file_returns _ _ _ _ transfer
        | (rename_i other; rw [target] at other; cases other)

open LinuxUser.Syscalls.Files in
/-- A dispatched `read` returns when every descriptor of the caller selects a regular file. -/
theorem read_returns {k : KernelData} {raw answers cpu r} (targets : FileTargets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) : ∃ v, r.outcome = .returns v := by
  have which : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  obtain ⟨last, run, _⟩ := Cleanup.OpenEvents.dispatch_outcome_events which ran
  exact growing_stacks_post (Read.execute (.decode raw)) FileTargets
    (fun v _ => ∃ x, v = .returns x)
    (fun _ _ _ b body => read_body_returns _ b body)
    (fun k id st n pm kind old => old.grow id st n pm kind) (ctx := ⟨k, answers, [], none, cpu⟩)
    targets run

end K2a
end ProvableZdr.Gate.Proof.Boot
