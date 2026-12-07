import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenParentFrame
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationStep
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead

/-! # `ParentIsolationAt` and `ChildHandlersReadAt`

The two kernel inputs of `childStepHiddenParentFrame_of` (`HiddenParentFrame.lean`).

`ParentIsolationAt`: carried by the single history induction as the `InvariantExtra` field
`parentIsolation`, with the step supplier in `ParentIsolationStep.lean` (no second induction).

`ChildHandlersReadAt`: The `HandlerReadOn.of_io_mmap_exec_exit` closes `open` and
`prlimit64` from read-only isolation. Of the raw handlers, `read`, `write`, `readv` and `writev` are
closed by `ChildReadsIO.io_readOn` (a page walk: no catalog frame states PID 1's pages, see
`ChildReadsIO.lean`), `mmap` by `ChildMmapRead.mmap_readOn`, `exit_group` by
`ChildExitRead.exitGroup_readOn`, and `execve` by `ChildExecRead.execve_readOn`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Reduced to `ChildExecRead` by `childRawHandlersRead_of`,
`childMmapExecExitRead_of` and `childExecExitRead_of`. With PID 1's mappings isolated, a child's `read`, `write`, `mmap`, `readv`, `writev`, `execve` or `exit_group` keeps every
readable byte of PID 1 outside the measured BSS: the `rest` input of
`HandlerReadOn.of_io_mmap_exec_exit`. Why true: these handlers store only into the caller's
space (whose pages PID 1 does not map) and the kernel's tables. -/
def ChildRawHandlersRead : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external →
    ∀ (answers : List Syscalls.Answer) (a : Nat) (b : UInt8), ¬ Pid1BssAddress a →
      Control.gateByte s a = some b → KernelFrame.HandlerReadOn [0,1,9,19,20,59,231] s answers a b

/-- `ChildRawHandlersRead` for `mmap`, `execve` and `exit_group`. Reduced to `ChildExecExitRead`
by `childMmapExecExitRead_of` (`mmap`: `ChildMmapRead.mmap_readOn`). -/
def ChildMmapExecExitRead : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external →
    ∀ (answers : List Syscalls.Answer) (a : Nat) (b : UInt8), ¬ Pid1BssAddress a →
      Control.gateByte s a = some b → KernelFrame.HandlerReadOn [9,59,231] s answers a b

/-- `ChildRawHandlersRead` for `execve` and `exit_group`. Reduced to `ChildExecRead` by
`childExecExitRead_of` (`exit_group`: `ChildExitRead.exitGroup_readOn`). -/
def ChildExecExitRead : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external →
    ∀ (answers : List Syscalls.Answer) (a : Nat) (b : UInt8), ¬ Pid1BssAddress a →
      Control.gateByte s a = some b → KernelFrame.HandlerReadOn [59,231] s answers a b

/-- `ChildRawHandlersRead` for `execve`, proved by `ChildExecRead.execve_readOn`.
Why true: `execve` replaces only the caller's space (whose pages PID 1 does not map) and edits
the kernel's tables. -/
def ChildExecRead : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external →
    ∀ (answers : List Syscalls.Answer) (a : Nat) (b : UInt8), ¬ Pid1BssAddress a →
      Control.gateByte s a = some b → KernelFrame.HandlerReadOn [59] s answers a b

/-- `ChildExecExitRead` from the `exit_group` row (`ChildExitRead.exitGroup_readOn`) and `execve`. -/
theorem childExecExitRead_of (prefixAt : PrefixAt) (rest : ChildExecRead) : ChildExecExitRead := by
  intro h s w inv mi iso answers a b outside read tid r call child found member ran
  by_cases exit : (Engine.syscallNumber call.entry.context).toNat ∈ [231]
  · exact ChildExitRead.exitGroup_readOn inv mi (prefixAt inv mi).1 read (iso.readonly a) call child found
      exit ran
  · exact rest inv mi iso answers a b outside read call child found
      ((show ∀ n ∈ [59,231], n ∉ [231] → n ∈ [59] by decide) _ member exit) ran

/-- `ChildMmapExecExitRead` from the `mmap` row (`ChildMmapRead.mmap_readOn`) and the other two. -/
theorem childMmapExecExitRead_of (prefixAt : PrefixAt) (rest : ChildExecExitRead) :
    ChildMmapExecExitRead := by
  intro h s w inv mi iso answers a b outside read tid r call child found member ran
  by_cases nine : (Engine.syscallNumber call.entry.context).toNat ∈ [9]
  · exact ChildMmapRead.mmap_readOn inv mi (prefixAt inv mi).1 read call child found nine ran
  · exact rest inv mi iso answers a b outside read call child found
      ((show ∀ n ∈ [9,59,231], n ∉ [9] → n ∈ [59,231] by decide) _ member nine) ran

/-- `ChildRawHandlersRead` from the I/O rows (`ChildReadsIO.io_readOn`) and the other three. -/
theorem childRawHandlersRead_of (prefixAt : PrefixAt) (rest : ChildMmapExecExitRead) :
    ChildRawHandlersRead := by
  intro h s w inv mi iso answers a b outside read tid r call child found member ran
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact ChildReadsIO.io_readOn inv mi (prefixAt inv mi).1 read (iso.readonly a) call child found io ran
  · exact rest inv mi iso answers a b outside read call child found
      ((show ∀ n ∈ [0,1,9,19,20,59,231], n ∉ [0,1,19,20] → n ∈ [9,59,231] by decide) _ member io) ran

/-! ## `ChildHandlersReadAt` -/

/-- `ChildHandlersReadAt` from `PrefixAt` and the raw handlers:
`HandlerReadOn.of_io_mmap_exec_exit`, with the read-only isolation from `ParentIsolation`. -/
theorem childHandlersReadAt_of (prefixAt : PrefixAt) (raw : ChildRawHandlersRead) :
    ChildHandlersReadAt :=
  fun inv mi iso answers a b outside read =>
    KernelFrame.HandlerReadOn.of_io_mmap_exec_exit inv mi (prefixAt inv mi).1 read (iso.readonly a)
      (raw inv mi iso answers a b outside read)

/-- `ChildHandlersReadAt` with the I/O rows closed. -/
theorem childHandlersReadAt_of_rest (prefixAt : PrefixAt) (rest : ChildMmapExecExitRead) :
    ChildHandlersReadAt :=
  childHandlersReadAt_of prefixAt (childRawHandlersRead_of prefixAt rest)

/-- `ChildHandlersReadAt` with the I/O and `mmap` rows closed. -/
theorem childHandlersReadAt_of_execExit (prefixAt : PrefixAt) (rest : ChildExecExitRead) :
    ChildHandlersReadAt :=
  childHandlersReadAt_of_rest prefixAt (childMmapExecExitRead_of prefixAt rest)

/-- `ChildHandlersReadAt` with the I/O, `mmap` and `exit_group` rows closed. -/
theorem childHandlersReadAt_of_exec (prefixAt : PrefixAt) (rest : ChildExecRead) :
    ChildHandlersReadAt :=
  childHandlersReadAt_of_execExit prefixAt (childExecExitRead_of prefixAt rest)

/-- Every child handler preserves the parent's readable bytes, from isolation and the prefix facts. -/
theorem childHandlersReadAt_of_prefix (prefixAt : PrefixAt) : ChildHandlersReadAt := by
  apply childHandlersReadAt_of_exec prefixAt
  intro h s w inv mi iso answers a b _ read
  exact ChildExecRead.execve_readOn inv mi (prefixAt inv mi).1 read (iso.readonly a)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
