import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRead
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

/-! # A pipe read and the other pipes

`Pipe.read` on pipe `id` stores only pipe `id` (`setPipe`), so any other pipe keeps its state; on
`id` it keeps the queued bytes or returns a count below `2^63`, and then the tasks are unchanged
(`pipeRead_sink`): the copy-out stores user memory and the wake-ups touch only epoll interests. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWPipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open ProvableZdr.Gate.Proof.KernelFrame (StoreEdits)
open SinkRead (bytesOf from_run pipeOf_run setPipe_run bytesOf_of_pipes)

set_option maxRecDepth 8000

/-! ## The task table across a walk -/

/-- The task table is unchanged. -/
def TasksEq (k u : KernelData) : Prop := u.tasks = k.tasks

instance : Pre TasksEq := ⟨fun _ => rfl, fun ab bc => Eq.trans bc ab⟩

namespace TasksEq

theorem of_stores {k u : KernelData} (h : StoreEdits k u) : TasksEq k u := by
  cases Procs.MemoryFrame.of_stores h; rfl

theorem copyToUser {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) :
    TasksEq k u := of_stores (StoreEdits.copy copied)

theorem failedStore (k : KernelData) (addr n : Nat) : TasksEq k (k.failedStore addr n) :=
  of_stores (StoreEdits.failedStore k addr n)

theorem copyFilePages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    TasksEq k (k.copyFilePages id addr n) := of_stores (StoreEdits.pages k id addr n)

end TasksEq

local macro "srw_tasks_base" : tactic => `(tactic| first
  | with_reducible exact (Pre.refl (R := TasksEq) _)
  | with_reducible refine (Pre.trans (R := TasksEq) ?_ (TasksEq.copyToUser (by with_reducible assumption)))
  | with_reducible exact TasksEq.failedStore _ _ _
  | with_reducible exact TasksEq.copyFilePages _ _ _ _
  | (show _ = _; ttys_eq; done)
  | (unfold TasksEq; ttys_eq; done))

local macro "srw_tasks_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | srw_tasks_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; srw_tasks_base)
  | ((with_reducible show ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.ExP _ _); intro _ _; (try dsimp only); srw_tasks_base)
  | ((with_reducible show ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.OptP _ _); intro _ _; (try dsimp only); srw_tasks_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

local macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TasksEq _ _); srw_tasks_leaf; done))

/-! ## The pipe read -/

set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

set_option maxHeartbeats 4000000 in
/-- `readPass` on pipe `id` keeps every other pipe, and keeps the bytes of `id` or returns a
positive count with the tasks unchanged. -/
theorem readPass_sink (sink : PipeId) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ran : (ReadPass file opened id buffers count first).run ctx = .ok (out, last)) :
    (sink ≠ id → last.kernel.pipe? sink = ctx.kernel.pipe? sink) ∧
      (bytesOf last.kernel id = bytesOf ctx.kernel id ∨
        ((∃ n : Nat, 0 < n ∧ n ≤ count ∧ out = .returns (BitVec.ofNat 64 n)) ∧
          last.kernel.tasks = ctx.kernel.tasks)) := by
  have bytes := SinkRead.readPass_bytes file opened id buffers count first ran
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  unfold LinuxLemmas.PipeRead.oldReadPass at ran
  have ran0 := ran
  obtain ⟨pipe, mid, got, rest0⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨rfl, found⟩ := pipeOf_run got
  split at rest0
  · have pe : PipesEq mid.kernel last.kernel := from_run (R := PipesEq) (by repeat' hwalk) rest0
    exact ⟨fun _ => by unfold KernelData.pipe?; rw [pe], .inl (bytesOf_of_pipes pe)⟩
  · obtain ⟨copied, sc, scat, rest1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok rest0
    have pe : PipesEq mid.kernel sc.kernel := from_run (R := PipesEq) (by repeat' hwalk) scat
    have te : TasksEq mid.kernel sc.kernel := from_run (R := TasksEq) (by repeat' hwalk) scat
    obtain ⟨_, c1, setp, rest2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok rest1
    have c1k := setPipe_run setp
    have pe2 : PipesEq c1.kernel last.kernel := from_run (R := PipesEq) (by repeat' hwalk) rest2
    have te2 : TasksEq c1.kernel last.kernel := from_run (R := TasksEq) (by repeat' hwalk) rest2
    have pe' : sc.kernel.pipes = mid.kernel.pipes := pe
    have pe2' : last.kernel.pipes = c1.kernel.pipes := pe2
    refine ⟨fun ne => ?_, ?_⟩
    · unfold KernelData.pipe?
      rw [pe2', c1k]
      simp [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, pe', Ne.symm ne]
    · rcases bytes with h | h
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        have te2' : last.kernel.tasks = c1.kernel.tasks := te2
        rw [te2', c1k]
        exact te

set_option quotPrecheck false
local notation "ReadIterator" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator

set_option maxHeartbeats 4000000 in
/-- `read` on pipe end `file` of pipe `id` keeps every other pipe, and keeps the bytes of `id` or
returns a count below `2^63` with the tasks unchanged. -/
theorem pipeRead_sink (sink : PipeId) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffer count : BitVec 64) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.read file opened id buffer count).run ctx = .ok (out, last)) :
    (sink ≠ id → last.kernel.pipe? sink = ctx.kernel.pipe? sink) ∧
      (bytesOf last.kernel id = bytesOf ctx.kernel id ∨
        ((∃ n : Nat, n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)) ∧
          last.kernel.tasks = ctx.kernel.tasks)) := by
  unfold Pipe.read at ran
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  intro ran0
  dsimp only at ran0
  split at ran0
  · cases ran0; exact ⟨fun _ => rfl, .inl rfl⟩
  obtain ⟨pipe, mid, got, ran1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨rfl, _⟩ := pipeOf_run got
  obtain ⟨c, c2, gotc, ran2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj gotc)
  split at ran2
  · cases ran2; exact ⟨fun _ => rfl, .inl rfl⟩
  · have h := readPass_sink sink file opened id _ _ true ran2
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | ⟨⟨n, _, le, rfl⟩, ts⟩
    · exact .inl h2
    · refine .inr ⟨⟨n, ?_, rfl⟩, ts⟩
      have : n ≤ Files.maxRwCount := Nat.le_trans le (Nat.min_le_right _ _)
      unfold Files.maxRwCount at this
      omega

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWPipe
