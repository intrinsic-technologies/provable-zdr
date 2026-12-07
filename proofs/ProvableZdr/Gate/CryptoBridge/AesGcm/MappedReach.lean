import ProvableZdr.Gate.CryptoBridge.AesGcm.MappedInput
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedInstruction
import ProvableZdr.Gate.CryptoBridge.AesGcm.Guards

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program
open LinuxUser LinuxUserProofs

/-- Every allocated data byte in this lifted store is watched by the caller. -/
def WatchedStore (watch : BitVec 64 → Prop) (mem : Ram) : Prop :=
  ∀ a, mem[a]?.isSome → watch a

private theorem watched_after_writes {watch} {s : RamState} {e : Effect}
    (supported : WatchedStore watch s.external) (existing : WritesPresent e s.external) :
    WatchedStore watch (applyWrites s e.writes).external := by
  intro a present
  apply supported a
  by_cases hit : ∃ w ∈ e.writes, w.component.Covers a
  · obtain ⟨w, member, covers⟩ := hit
    exact existing _ (Effect.mem_components.mpr (.inl ⟨w, member, rfl⟩)) a covers
  · rw [_root_.AesGcm.CFG.Lift.applyWrites_external_of_not_covers s _ a
      (fun w member covers => hit ⟨w, member, covers⟩)] at present
    exact present

theorem WatchedStore.after_op {code watch n} {op : Op n} {vs mem val next}
    (supported : WatchedStore watch mem) (step : op.eval code vs mem = some (val, next)) :
    WatchedStore watch next := by
  cases op <;> simp only [Op.eval] at step
  case exec p pre e reads =>
    split at step
    · rename_i guard
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj step)
      apply watched_after_writes
      · simpa only [Op.state_external] using supported
      · simpa only [Op.state_external] using guard.2.2
    · contradiction
  case expect =>
    split at step <;> first | contradiction | exact (Prod.mk.inj (Option.some.inj step)).2 ▸ supported
  all_goals first | contradiction | exact (Prod.mk.inj (Option.some.inj step)).2 ▸ supported

private def transferWatched (watch : BitVec 64 → Prop) :
    Transfer Value Ram Label signature Reg.count → Prop
  | .jump l | .call l _ => WatchedStore watch l.store
  | .returned out => WatchedStore watch out.store
  | .stuck => True

private theorem block_watched {code watch n} (b : Block Op Label signature Reg.count n)
    {vs mem} (supported : WatchedStore watch mem) :
    transferWatched watch (b.eval (dialect code) vs mem) := by
  induction b generalizing mem with
  | letOp op ix tail ih =>
    simp only [Block.eval]
    cases h : (dialect code).eval op (vs.select ix) mem with
    | none => trivial
    | some p => exact ih (supported.after_op h)
  | terminate term =>
    cases term <;> simp only [Block.eval, Terminator.eval]
    case condBr => split <;> exact supported
    all_goals exact supported

private theorem watched_step {code watch} {s t : lifted.State} (supported : WatchedStore watch s.location.store)
    (step : program.step (dialect code) s = .next t) : WatchedStore watch t.location.store := by
  have block := block_watched (code := code) (vs := s.location.arguments) (program.blocks _) supported
  change transferWatched watch (program.runBlock (dialect code) s.location) at block
  unfold Program.step at step
  cases h : program.runBlock (dialect code) s.location <;> rw [h] at block step
  case returned out =>
    cases hs : s.stack with
    | nil => simp [Transfer.next, hs] at step
    | cons fr rest =>
      simp only [Transfer.next, hs] at step
      split at step <;> first | contradiction | cases step; exact block
  all_goals first | contradiction | cases step; exact block

theorem WatchedStore.reaches {code watch} {s t : lifted.State} (supported : WatchedStore watch s.location.store)
    (path : (program.sem (dialect code)).Reaches s t) : WatchedStore watch t.location.store := by
  induction path with
  | refl => exact supported
  | step edge _ ih => exact ih (watched_step supported edge)

theorem WatchedStore.atOperation {watch code n k} {op : Op k} {args localMem}
    {b : Block Op Label signature Reg.count n} {vs mem} (supported : WatchedStore watch mem)
    (atOp : AtOperation code op args localMem b vs mem) : WatchedStore watch localMem := by
  induction atOp with
  | head => exact supported
  | next step _ ih => exact ih (supported.after_op step)

end ProvableZdr.Gate.CryptoBridge.AesGcm
