import ProvableZdr.Gate.Proof.Machine.Quiet.CounterWaits

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions KernelFrame Counter
open scoped Counter

private theorem lookup {k u : KernelData} {task addr key share}
    (ran : Futex.lookup? k task addr share = some (key,u)) : StoreEdits k u := by
  cases share with
  | false =>
    exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitMemory ProvableZdr.Gate.Proof.Procs.MemoryFrame.futexLookup) ran
  | true =>
    unfold Futex.lookup? at ran
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, ite_true] at ran
    obtain ⟨_, _, r⟩ := ran
    cases r
    exact .refl _

private theorem access (t : Task) (a : AddressSpace.Access) (addr n : Nat) :
    Walk.Reads (checkUserAccessFor t a addr n) := by
  unfold checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply Walk.Reads.succeeds | (rintro _ _ _ ⟨⟩; rfl) | reads_step

private theorem put {base k : KernelData} (h : Table base k) : Keeps base (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

private theorem inspect {base : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, Table base c.kernel → Keeps base (f c)) : Keeps base (get >>= f) :=
  fun {c _ _} held ran => rest c held held (Transfers.run_get_bind ran)

private theorem expiry (base : KernelData) (d : Option Deadline) : Keeps base (Time.readExpiry d) := by
  unfold Time.readExpiry
  cases d <;> first | apply KernelKeeps.stop | apply Counter.drop
  unfold Time.readAtOrAfter
  repeat' counter_step

private theorem retry (base : KernelData) (tid t entry wait) :
    Keeps base ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.retry) tid t entry wait) := by
  expandWait LinuxUser.Syscalls.Futex retry
  have allowed (task a addr n) : Keeps base (checkUserAccessFor task a addr n) :=
    fun h ran => access task a addr n ran ▸ h
  have backing (s addr) : Keeps base ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) s addr) := by
    expandWait LinuxUser.Syscalls.Futex checkBacking
    repeat' counter_step
  repeat' first
    | with_reducible apply allowed
    | with_reducible apply backing
    | (with_reducible apply put; exact (memory_ttys (Procs.MemoryFrame.of_stores (lookup (by assumption)))).trans (by assumption))
    | with_reducible apply inspect; intro c prior
    | counter_step

private theorem choice (base : KernelData) (signalPending : Bool) :
    Keeps base (Futex.ResumeChoice.read signalPending) := by
  unfold Futex.ResumeChoice.read
  repeat' counter_step

theorem futexFrames (tid t e w) : WaitFrames TtyKept tid t e (.futex w) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Counter.act
    intro base
    unfold Futex.resume
    repeat' first
      | with_reducible apply retry | with_reducible apply choice | with_reducible apply expiry
      | counter_step
  · intro op h; cases h; rintro _ _ _ ⟨⟩; exact .refl _
  · rintro out _ _ _ ⟨⟩; exact .refl _

end ProvableZdr.Gate.Proof.Quiet.Retry
