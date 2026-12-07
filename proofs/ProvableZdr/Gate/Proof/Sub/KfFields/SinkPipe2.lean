import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch

/-! # `pipe2` keeps the sink

`pipe2` inserts a fresh, empty pipe: `KernelData.freshPipe` is one past the largest pipe id
(`fresh_absent`), so an existing sink is a different id, and a sink that was absent gets no bytes.
Every other step keeps the pipe table (`create_keep`); stack growth keeps it too (`pipe2_row`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkPipe2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB)
open SinkRead (bytesOf from_run)

set_option maxRecDepth 8000

theorem fresh_absent (k : KernelData) : k.pipe? k.freshPipe = none := by
  unfold KernelData.pipe? KernelData.freshPipe
  split
  · rename_i h hm
    cases hg : k.pipes.get? (h+1) with
    | none => rfl
    | some p =>
      exfalso
      have mem : (h+1) ∈ k.pipes := by
        rw [Std.TreeMap.mem_iff_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?, hg]; rfl
      have all := (Std.TreeMap.maxKey?_le (t := k.pipes) (k := h)).mp (by
        intro k' e; rw [hm] at e; cases e; simp) (h+1) mem
      simp [Nat.compare_eq_gt.mpr (Nat.lt_succ_self h)] at all
  · rename_i hm
    have empty := Std.TreeMap.maxKey?_eq_none_iff.mp hm
    cases hg : k.pipes.get? 0 with
    | none => rfl
    | some p =>
      exfalso
      have mem : (0:Nat) ∈ k.pipes := by
        rw [Std.TreeMap.mem_iff_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?, hg]; rfl
      rw [Std.TreeMap.isEmpty_iff_forall_not_mem] at empty
      exact empty 0 mem

theorem keepB_pipes_left {sink : PipeId} {k k' u : KernelData} (h : KeepB sink k' u)
    (same : k'.pipes = k.pipes) : KeepB sink k u := by
  rcases h with h | h
  · left; rw [h]; unfold bytesOf KernelData.pipe?; rw [same]
  · exact .inr h

theorem fresh_pipes {k u : KernelData} (same : u.pipes = k.pipes) : u.freshPipe = k.freshPipe := by
  unfold KernelData.freshPipe; rw [same]

set_option maxHeartbeats 4000000 in
theorem create_keep (sink : PipeId) (fildes : BitVec 64) (flags : BitVec 32) {ctx last : Context} {v : BitVec 64}
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) : KeepB sink ctx.kernel last.kernel := by
  unfold Pipe.create at ran
  split at ran
  · cases ran; exact KeepB.refl _
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
  -- lean-x86: the reply's `Pipe.Allocation.read` comes first; a failed allocation returns.
  obtain ⟨d0, c0, r0, ran⟩ := run_bind_ok ran
  have e0 := from_run (R := PipesEq) (by repeat' hwalk) r0
  split at ran
  case' h_1 => exact KeepB.of_eq (Pre.trans e0 (from_run (R := PipesEq) (by repeat' hwalk) ran))
  all_goals
    obtain ⟨table, c1, r1, ran⟩ := run_bind_ok ran
    have e1 := Pre.trans e0 (from_run (R := PipesEq) (by repeat' hwalk) r1)
    obtain ⟨lim, c2, r2, ran⟩ := run_bind_ok ran
    have e2 := Pre.trans e1 (from_run (R := PipesEq) (by repeat' hwalk) r2)
    obtain ⟨d1, c3, r3, ran⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r3)
    obtain ⟨ch, c4, r4, ran⟩ := run_bind_ok ran
    have e4 := Pre.trans e2 (from_run (R := PipesEq) (by repeat' hwalk) r4)
    split at ran
    · exact KeepB.of_eq (Pre.trans e4 (from_run (R := PipesEq) (by repeat' hwalk) ran))
    obtain ⟨d3, c5, r5, ran⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r5)
    obtain ⟨ch2, c6, r6, ran⟩ := run_bind_ok ran
    have e6 := Pre.trans e4 (from_run (R := PipesEq) (by repeat' hwalk) r6)
    split at ran
    · exact KeepB.of_eq (Pre.trans e6 (from_run (R := PipesEq) (by repeat' hwalk) ran))
    obtain ⟨ok, c7, r7, ran⟩ := run_bind_ok ran
    have e7 := Pre.trans e6 (from_run (R := PipesEq) (by repeat' hwalk) r7)
    split at ran
    · exact KeepB.of_eq (Pre.trans e7 (from_run (R := PipesEq) (by repeat' hwalk) ran))
    obtain ⟨tk, c8, r8, ran⟩ := run_bind_ok ran
    have e8 := Pre.trans e7 (from_run (R := PipesEq) (by repeat' hwalk) r8)
    obtain ⟨d7, c9, r9, ran⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r9)
    obtain ⟨_, c10, r10, ran⟩ := run_bind_ok ran
    have e10 := from_run (R := PipesEq) (by repeat' hwalk) r10
    obtain ⟨_, c11, r11, ran⟩ := run_bind_ok ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    have k11 : c11.kernel = {c10.kernel with pipes := c10.kernel.pipes.insert c8.kernel.freshPipe {}} := by
      cases r11; rfl
    have absent : ctx.kernel.pipe? c8.kernel.freshPipe = none := by
      rw [fresh_pipes e8]; exact fresh_absent _
    left
    unfold bytesOf
    rw [k11]
    by_cases hs : sink = c8.kernel.freshPipe
    · subst hs
      rw [absent]
      simp [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    · have old : ctx.kernel.pipe? sink = c10.kernel.pipe? sink := by
        unfold KernelData.pipe?; rw [e10, e8]
      rw [old]
      simp [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Ne.symm hs]

/-- Syscall 293 (`pipe2`) keeps the sink. -/
theorem pipe2_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {v : BitVec 64}
    (ran : (growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))).run ctx = .ok (v, last)) :
    KeepB sink ctx.kernel last.kernel :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := fun k => k.pipes = ctx.kernel.pipes)
    (Q := fun _ u => KeepB sink ctx.kernel u)
    (fun k id start count perm kind h => (PipesEq.grow k id start count perm kind).trans h)
    (fun h r => keepB_pipes_left (create_keep sink _ _ r) h) rfl ran

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkPipe2
