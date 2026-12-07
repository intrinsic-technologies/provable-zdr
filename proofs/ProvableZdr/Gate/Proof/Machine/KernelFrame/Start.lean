import LinuxUserProofs.VM.GrowingStacks
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.FileState
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The complete byte footprint of one scalar store, including the CoW-only fault path. -/
def Scalar32 (k u : KernelData) (addr : BitVec 64) (w : BitVec 32) : Prop :=
  k.copyToUser addr.toNat (littleEndianBytes w.toNat 4) = some u ∨ u = k.failedStore addr.toNat 4

theorem Scalar32.edits {k u addr w} (h : Scalar32 k u addr w) : StoreEdits k u := by
  rcases h with copied | rfl
  · exact .copy copied
  · exact .failedStore _ _ _

theorem scalar32 {address : BitVec 64} {w : BitVec 32} {ctx mid : Context} {b : Bool}
    (run : (writeUser32 address w).run ctx = .ok (b, mid)) : Scalar32 ctx.kernel mid.kernel address w := by
  unfold writeUser32 at run; unfold_writeUserScalar at run
  obtain ⟨_, m1, r1, run⟩ := run_bind_ok run
  have k1 := Contracts.Attempt.checkUserAccess_keeps _ _ _ ctx _ m1 r1
  obtain ⟨c2, m2, r2, run⟩ := run_bind_ok run
  cases r2
  dsimp only at run
  split at run
  · rename_i k stored
    have copied : m1.kernel.copyToUser address.toNat (littleEndianBytes w.toNat 4) = some k := by
      split at stored <;> first | contradiction | exact stored
    obtain ⟨ok, m3, r3, run⟩ := run_bind_ok run
    have k3 := Contracts.Attempt.KeepsKernel.readSucceedsOr _ _ _ _ r3
    cases ok
    · simp only [Bool.not_false, ite_true] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases run; cases r4
      rw [← k1]
      right
      change m3.kernel.failedStore _ _ = _
      rw [k3]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, m4, r4, run⟩ := run_bind_ok run
      cases r4; cases run
      rw [← k1]; exact .inl copied
  · obtain ⟨_, m3, r3, run⟩ := run_bind_ok run
    cases run; cases r3
    rw [← k1]
    exact .inr rfl

theorem StoreEdits.write32 {address : BitVec 64} {w : BitVec 32} {ctx mid : Context} {b : Bool}
    (run : (writeUser32 address w).run ctx = .ok (b, mid)) : StoreEdits ctx.kernel mid.kernel :=
  (scalar32 run).edits

/-- The successful or faulting start-store uses the actual child TID and start address. -/
def StartAt (k u : KernelData) (addr : BitVec 64) : Prop :=
  ∃ v tid, Grows k v ∧ v.current = some tid ∧
    (addr = 0 ∧ u = v ∨ addr ≠ 0 ∧ Scalar32 v u addr (BitVec.ofNat 32 tid.val))

def Start (k u : KernelData) : Prop := ∃ v, Grows k v ∧ StoreEdits v u

/-- The optional child-TID store runs after zero or more stack-growth retries. -/
theorem start_at {k : KernelData} {address answers cpu r}
    (run : Syscalls.run k answers (Clone.start address) cpu = .ok r) : StartAt k r.kernel address := by
  apply Contracts.Sink.run_result_kernel (R := fun u => StartAt k u address) _ _ run
  intro ctx value last same body
  unfold Clone.start at body
  apply stack_retries (Q := fun _ v => StartAt k v address) _ body
  intro c mid n growth accepted
  obtain ⟨id, nxt, got, tail⟩ := run_bind_ok accepted
  obtain ⟨rfl, selected⟩ := run_getCurrent got
  split at tail
  · obtain ⟨written, after, store, finish⟩ := run_bind_ok tail
    cases finish
    exact ⟨_, _, same ▸ growth, selected, .inr ⟨by simpa using ‹(address != 0) = true›, scalar32 store⟩⟩
  · cases tail
    exact ⟨_, _, same ▸ growth, selected, .inl ⟨by simpa using ‹¬ (address != 0) = true›, rfl⟩⟩

theorem StartAt.edits {k u addr} (h : StartAt k u addr) : Start k u := by
  obtain ⟨v, tid, growth, _, ⟨_, rfl⟩ | ⟨_, store⟩⟩ := h
  · exact ⟨_, growth, .refl _⟩
  · exact ⟨_, growth, store.edits⟩

theorem start {k : KernelData} {address answers cpu r}
    (run : Syscalls.run k answers (Clone.start address) cpu = .ok r) : Start k r.kernel :=
  (start_at run).edits

theorem start_zero {k : KernelData} {answers cpu r tid} (current : k.current = some tid)
    (run : Syscalls.run k answers (Clone.start 0) cpu = .ok r) : r.kernel = k := by
  apply Contracts.Sink.run_result_kernel (R := fun v => v = k) _ _ run
  intro ctx value last same ran
  have selected : ctx.kernel.current = some tid := (congrArg KernelData.current same).trans current
  have finish {op : SysM (BitVec 64)} (wrapped : (growingStacks op).run ctx = .ok (value, last))
      (first : op.run {ctx with failedGrowths := some []} = .ok (0, {ctx with failedGrowths := some []})) :
      last.kernel = k := by
    rw [VM.growingStacks_run_ok _ _ _ _ first] at wrapped
    cases wrapped; exact same
  apply finish ran
  simp [getCurrent, StateT.run_bind, StateT.run_get, StateT.run_pure, selected]
  rfl

theorem Start.memory {k u} (frame : Start k u) : Procs.MemoryFrame k u := by
  obtain ⟨v, growth, store⟩ := frame
  apply Procs.MemoryFrame.trans _ (.of_stores store)
  apply growth.induct_state (.refl k)
  intro g id st n region hit prior
  unfold StackGrowth.grow
  split
  · exact prior
  · exact prior.trans ((Procs.MemoryFrame.fresh ..).trans (.modifySpace ..))

theorem StoreEdits.omits {k u sid} (edit : StoreEdits k u) (old : Fields.File7.OmitsModel k sid) :
    Fields.File7.OmitsModel u sid := by
  induction edit with
  | refl => exact old
  | backing => exact old
  | trans _ _ a b => exact b (a old)
  | @page k u id p copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
    obtain ⟨_, _, ⟨_, backing⟩, _, rfl⟩ := copied
    apply Fields.File7.mapped_iff.mpr
    exact (show Fields.File7.SpaceMappedOmit {k with backing} sid from Fields.File7.mapped_iff.mp old).modify _ _
      (fun _ _ prior => prior.setPage _ _)

theorem Start.omits {k u sid} (start : Start k u) (old : Fields.File7.OmitsModel k sid) :
    Fields.File7.OmitsModel u sid := by
  obtain ⟨v, retries, store⟩ := start
  exact store.omits (Fields.File7.grows_omits retries old)

theorem Start.owned {k u} (frame : Start k u) (old : Fields.File7.ModelMappingOwned k) :
    Fields.File7.ModelMappingOwned u := by
  have rows {v : KernelData} (mem : Procs.MemoryFrame k v) : v.tasks = k.tasks := by cases mem; rfl
  have tasks := rows frame.memory
  intro sid sp row pair inside pg tag file
  by_cases first : sid = ⟨0⟩
  · exact .inl first
  right
  apply Classical.byContradiction
  intro missing
  have noMap : Fields.File7.OmitsModel k sid := by
    intro prev was m member f kind model
    rcases old sid prev was m member f kind model with zero | owned
    · exact first zero
    · exact missing (by simpa only [KernelData.task?, tasks] using owned)
  exact frame.omits noMap sp row pair inside pg tag file

end ProvableZdr.Gate.Proof.KernelFrame
