import ProvableZdr.Gate.Proof.Files.UserCopy

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

private theorem process_frame (k : KernelData) (id f) : CopyFrame k (k.modifyProcess id f) :=
  ⟨rfl,rfl,fun h => ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩⟩

private theorem signal_frame_loop {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : CopyFrame initial start.2)
    (each : ∀ x p, CopyFrame initial p.2 →
      match body x p with
      | .done k | .yield k => CopyFrame initial k.2) :
    CopyFrame initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

/-- Shared-signal retargeting can wake siblings by updating their task entries. -/
theorem retarget_frame (k : KernelData) (tid t mask) : CopyFrame k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run,bind,pure]
  split
  · exact .refl _
  · apply signal_frame_loop
    · exact .refl _
    · intro x p kept
      obtain ⟨id,other⟩ := x
      obtain ⟨bits,kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;> simp only [noBits,ite_true,ite_false,Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes,ite_true,ite_false,Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (.modifyTask _ _ _))

/-- Entering do_exit retargets signals and records per-task and group exit work. -/
theorem begin_thread_frame (k : KernelData) (tid t status pf) :
    CopyFrame k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run,bind,pure]
  split
  · exact .refl _
  · have first := retarget_frame k tid t (~~~t.blockedSignals)
    repeat' first
      | exact first.trans (.modifyTask _ _ _)
      | exact (first.trans (.modifyTask _ _ _)).trans (process_frame _ _ _)
      | split

end ProvableZdr.Gate.Proof.Files
