import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextOrdinary
import ProvableZdr.Gate.Proof.Machine.ProcessMappings

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Procs
open Files.WriteActions (KernelKeeps)

abbrev Same (base k : KernelData) := k.fsContexts = base.fsContexts

theorem memory {base k u} (old : Same base k) (frame : MemoryFrame k u) : Same base u := by
  cases frame
  exact old

theorem growth {base} (k id start n perm kind) (old : Same base k) :
    Same base (StackGrowth.grow k id start n perm kind) := by
  unfold StackGrowth.grow
  split <;> exact old

theorem growing {base} {α : Type} {op : SysM α} (body : KernelKeeps (Same base) op) :
    KernelKeeps (Same base) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Same base) (Q := Same base) growth body old ran

/-- A returning handler and the final driver sweep both preserve the context table. -/
theorem returning {q : FsContext → Prop} {n : Nat} {f : RawArguments → SysM (BitVec 64)}
    (site : catalog.lookup (BitVec.ofNat 64 n) = some (Handler.returning f))
    (body : ∀ (base : KernelData) raw, KernelKeeps (Same base) (f raw)) :
    RawRows q [n] := by
  intro h s w tid answers r call _ _ _ member ran old
  have nr : Engine.syscallNumber call.entry.context = BitVec.ofNat 64 n := by
    simp [← List.mem_singleton.mp member]
  rw [nr] at ran
  obtain ⟨_, _, _, _, inner, _, sweep, eq⟩ := Files.dispatch_return site ran
  rw [eq]
  exact of_table_eq ((Files.driver_fs_contexts sweep).trans (body _ _ rfl inner)) old

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
