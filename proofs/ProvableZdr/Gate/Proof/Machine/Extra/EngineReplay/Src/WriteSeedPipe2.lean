import ProvableZdr.Gate.Proof.Sub.KfFields.SinkPipe2

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields
open SinkRead (from_run)
set_option maxRecDepth 8000

def EmptyAt (k : KernelData) (id : PipeId) : Prop :=
  ∀ p, k.pipe? id = some p → p.buffers = [] ∧ p.cachedPages = 0

def KeepsUnused (k u : KernelData) : Prop :=
  ∀ id, EmptyAt k id → EmptyAt u id

theorem KeepsUnused.refl (k : KernelData) : KeepsUnused k k := fun _ h => h

theorem KeepsUnused.trans {k m u} (a : KeepsUnused k m) (b : KeepsUnused m u) : KeepsUnused k u :=
  fun id h => b id (a id h)

theorem KeepsUnused.ofEq {k u} (same : PipesEq k u) : KeepsUnused k u := by
  intro id old p found
  exact old p (by simpa only [KernelData.pipe?,show u.pipes = k.pipes from same] using found)

theorem KeepsUnused.ofSub {k u} (sub : SinkRelease.PipesSub k u) : KeepsUnused k u :=
  fun id old p found => old p (sub id p found)

set_option maxHeartbeats 4000000 in
private theorem createKeeps (fildes : BitVec 64) (flags : BitVec 32) {ctx last : Context} {v : BitVec 64}
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) : KeepsUnused ctx.kernel last.kernel := by
  unfold Pipe.create at ran
  split at ran
  · cases ran; exact KeepsUnused.refl _
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
  split at ran
  · obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad
  -- lean-x86: the reply's `Pipe.Allocation.read` comes first; a failed allocation returns.
  obtain ⟨d0, c0, r0, ran⟩ := run_bind_ok ran
  have e0 := from_run (R := PipesEq) (by repeat' hwalk) r0
  split at ran
  case' h_1 => exact KeepsUnused.ofEq (Pre.trans e0 (from_run (R := PipesEq) (by repeat' hwalk) ran))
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
    · exact KeepsUnused.ofEq (Pre.trans e4 (from_run (R := PipesEq) (by repeat' hwalk) ran))
    obtain ⟨d3, c5, r5, ran⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r5)
    obtain ⟨ch2, c6, r6, ran⟩ := run_bind_ok ran
    have e6 := Pre.trans e4 (from_run (R := PipesEq) (by repeat' hwalk) r6)
    split at ran
    · exact KeepsUnused.ofEq (Pre.trans e6 (from_run (R := PipesEq) (by repeat' hwalk) ran))
    obtain ⟨ok, c7, r7, ran⟩ := run_bind_ok ran
    have e7 := Pre.trans e6 (from_run (R := PipesEq) (by repeat' hwalk) r7)
    split at ran
    · exact KeepsUnused.ofEq (Pre.trans e7 (from_run (R := PipesEq) (by repeat' hwalk) ran))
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
    intro id prior p found
    by_cases h : c8.kernel.freshPipe = id
    · subst id
      simp only [KernelData.pipe?,k11,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self,
        Option.some.injEq] at found
      cases found
      exact ⟨rfl,rfl⟩
    · apply prior p
      simp [KernelData.pipe?,k11,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,h] at found
      have eq : c10.kernel.pipes = ctx.kernel.pipes := e10.trans e8
      simpa only [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,eq] using found

theorem creation (raw : RawArguments) {ctx last : Context} {v : BitVec 64}
    (ran : (growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))).run ctx = .ok (v,last)) :
    KeepsUnused ctx.kernel last.kernel :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := fun k => k.pipes = ctx.kernel.pipes)
    (Q := fun _ u => KeepsUnused ctx.kernel u)
    (fun k id start count perm kind h => (PipesEq.grow k id start count perm kind).trans h)
    (fun h r => (KeepsUnused.ofEq h).trans (createKeeps _ _ r)) rfl ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
