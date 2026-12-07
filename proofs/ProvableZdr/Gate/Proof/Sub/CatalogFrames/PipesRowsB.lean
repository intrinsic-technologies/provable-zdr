import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # The pipe table across rows 10, 11, 12, 57 and 61 -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem pe_mprotect a : Walk.Act PipesEq (Memory.Mprotect.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_munmap a : Walk.Act PipesEq (Memory.Munmap.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_brk a : Walk.Act PipesEq (Memory.Brk.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_wait4 a : Walk.Act PipesEq (Wait4.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 2000000 in
/-- `fork` is `clone` with the flags `SIGCHLD` and no other argument; the flags decide every mode
test of `Clone.execute`, so the walk runs on the program left after evaluating them. -/
theorem pe_fork : Walk.Act PipesEq Fork.execute := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD, 0, 0, 0, 0⟩
  change Walk.Act PipesEq (Clone.execute args)
  have fork : args.isFork = true := by decide
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide
  have has (f : BitVec 32) (h : (BitVec.ofNat 32 Signal.SIGCHLD &&& f) = 0) :
      args.has f = false := by simp [args, Clone.Arguments.has, h]
  have stack : (args.stack != 0) = false := by decide
  simp only [Clone.execute, fork, flags, has Clone.CLONE_THREAD (by decide),
    has Clone.CLONE_SIGHAND (by decide), has Clone.CLONE_PARENT (by decide),
    has Clone.CLONE_SETTLS (by decide), has Clone.CLONE_PARENT_SETTID (by decide),
    has Clone.CLONE_FILES (by decide), has Clone.CLONE_FS (by decide),
    has Clone.CLONE_CHILD_SETTID (by decide), has Clone.CLONE_CHILD_CLEARTID (by decide),
    has Clone.CLONE_VM (by decide), has Clone.CLONE_NEWUSER (by decide),
    has Clone.CLONE_NEWPID (by decide), stack,
    Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  with_reducible refine Walk.Act.of_from (R := PipesEq) (fun _ => ?_)
  repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
