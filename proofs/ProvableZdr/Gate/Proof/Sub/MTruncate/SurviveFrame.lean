import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.ChildWalk

/-! A frame for one process identifier: the process stays in the table.

`Keeps q k u` says process `q` is in `u`'s table if it was in `k`'s. Every kernel update keeps
it except a removal of `q` itself (`reapProcess q`, or the erase in a parent notification). The
handler walk follows `SetterFrame`'s (`Action` for a whole operation, `From` for an update
computed from a kernel read earlier in the same handler), so a handler body whose updates all
keep `q` is discharged by unfolding it. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Process `q` is in the table after the change if it was before. -/
def Keeps (q : ProcessId) (k u : KernelData) : Prop := q ∈ k.processes → q ∈ u.processes

namespace Keeps

theorem refl (q : ProcessId) (k : KernelData) : Keeps q k k := id

theorem trans {q : ProcessId} {a b c : KernelData} (ab : Keeps q a b) (bc : Keeps q b c) :
    Keeps q a c :=
  fun h => bc (ab h)

theorem of_processes {q : ProcessId} {k u : KernelData} (same : u.processes = k.processes) :
    Keeps q k u :=
  fun h => same ▸ h

theorem modifyProcess (q : ProcessId) (k : KernelData) (id : ProcessId) (f : Process → Process) :
    Keeps q k (k.modifyProcess id f) :=
  fun h => Std.TreeMap.mem_modify.mpr h

theorem erase {q : ProcessId} (k : KernelData) {id : ProcessId} (other : id ≠ q) :
    Keeps q k {k with processes := k.processes.erase id} := by
  intro h
  refine Std.TreeMap.mem_erase.mpr ⟨fun eq => other (Std.LawfulEqCmp.eq_of_compare eq), h⟩

theorem reap {q : ProcessId} (k : KernelData) {id : ProcessId} (other : id ≠ q) :
    Keeps q k (k.reapProcess id) := by
  intro h
  refine Std.TreeMap.mem_erase.mpr ⟨fun eq => other (Std.LawfulEqCmp.eq_of_compare eq), h⟩

theorem of_setter {q : ProcessId} {k u : KernelData} (frame : SetterFrame k u) : Keeps q k u := by
  intro h
  have same := frame.processes q
  have hk : (k.process? q).isSome = true := Std.TreeMap.mem_iff_isSome_getElem?.mp h
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  change (u.process? q).isSome = true
  cases hu : u.process? q with
  | some _ => rfl
  | none =>
    cases hk' : k.process? q with
    | none => rw [hk'] at hk; cases hk
    | some p => rw [hu, hk'] at same; cases same

theorem of_quiet {q : ProcessId} {k u : KernelData} (quiet : Quiet k u) : Keeps q k u :=
  of_processes quiet.processes

end Keeps

/-! ## Walking a handler -/

namespace Action

end Action

namespace From

end From

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
