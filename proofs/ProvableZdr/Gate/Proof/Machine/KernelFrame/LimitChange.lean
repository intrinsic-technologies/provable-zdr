import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

private theorem reads {Φ : KernelData → Prop} {α : Type} {op : SysM α} (h : Walk.Reads op) :
    Files.WriteActions.KernelKeeps Φ op := fun held ran => h ran ▸ held

private theorem inspect {Φ : KernelData → Prop} {α : Type} (f : Context → SysM α)
    (body : ∀ c, Φ c.kernel → Files.WriteActions.KernelKeeps Φ (f c)) :
    Files.WriteActions.KernelKeeps Φ (get >>= f) :=
  fun {ctx _ _} h ran => body ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem prlimit_choice_reads (args target newRead) :
    Walk.Reads (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' reads_step

local macro "limit_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact current
  | with_reducible exact reads Walk.Reads.space
  | with_reducible exact reads (Walk.Reads.fault ..)
  | with_reducible apply required
  | with_reducible apply access
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem return_effect {Φ : KernelData → Prop} {k} (v : BitVec 64) (h : Φ k) :
    Files.WriteActions.KernelKeeps Φ (applyEffect (Effect.returning v k)) :=
  effect (e := Effect.returning v k) h

private theorem put {Φ : KernelData → Prop} {k : KernelData} (h : Φ k) :
    Files.WriteActions.KernelKeeps Φ (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

/-- A counted copy-out installs one `copyToUser` of the kernel it read. -/
private theorem counted {Φ : KernelData → Prop}
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u)
    (addr bytes n) : Files.WriteActions.KernelKeeps Φ (writeUserBytesWithCount addr bytes n) := by
  unfold writeUserBytesWithCount writeUserBytesEnd checkShortCopyFault
  repeat' first
    | (apply put; exact copy (by assumption) (by assumption))
    | with_reducible refine inspect _ (fun _ saved => ?_)
    | with_reducible exact answer
    | limit_step

/-- `storePair` first installs the given kernel, then copies the pair out. -/
private theorem store_pair {Φ : KernelData → Prop} {k} (h : Φ k)
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u) (addr pair n) :
    Files.WriteActions.KernelKeeps Φ (Prlimit64.storePair k addr pair n) := by
  unfold Prlimit64.storePair
  refine seq (put h) (fun _ => ?_)
  repeat' first
    | with_reducible apply counted copy
    | limit_step

set_option maxHeartbeats 800000 in
theorem prlimit_body {Φ : KernelData → Prop}
    (copy : ∀ {v u : KernelData} {addr bytes}, v.copyToUser addr bytes = some u → Φ v → Φ u)
    (set_limit : ∀ (v : KernelData) pid resource (limit : ResourceLimit), Φ v →
      Φ (v.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}))
    (args : Prlimit64.Arguments) : Files.WriteActions.KernelKeeps Φ (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  repeat' first
    | (apply return_effect; first | assumption | apply set_limit; assumption)
    | (apply store_pair <;> first | exact copy | assumption | apply set_limit; assumption)
    | with_reducible exact reads (prlimit_choice_reads ..)
    | with_reducible refine inspect _ (fun _ saved => ?_)
    | limit_step

end ProvableZdr.Gate.Proof.KernelFrame
