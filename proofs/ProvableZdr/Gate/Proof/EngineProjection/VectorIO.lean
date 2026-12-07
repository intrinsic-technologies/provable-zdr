import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WritePiece
import ProvableZdr.Gate.Proof.Sub.ChildFit.Dispatch
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvRegular
import ProvableZdr.Gate.Proof.Machine.CallPolicyFiles

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.VectorIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.PhaseWindows Sub.ChildFit

/-- The common readv/writev lookup preserves the entire context and identifies the slot. -/
theorem lookup {ctx last : Context} {out : Outcome} {fd : Nat}
    {tail : (table : FileTable) → AddressSpace →
      Option (Syscalls.Files.DescriptorContext ctx.kernel table) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      Syscalls.Files.descriptorContext? ctx.kernel table fd >>= fun d =>
        tail table space d).run ctx = .ok (out, last)) :
    ∃ table space d, ctx.kernel.currentFileTable? = some table ∧
      (∀ desc, d = some desc → desc.descriptor = fd) ∧
      (tail table space d).run ctx = .ok (out, last) := by
  obtain ⟨table, c, getTable, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := Transfers.run_getFileTable getTable
  obtain ⟨space, c, getSpace, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, _⟩ := Sub.ExecIsolation.run_getAddressSpace getSpace
  obtain ⟨d, c, getDesc, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, named⟩ := descriptor_run getDesc
  exact ⟨table, space, d, found, named, ran⟩

theorem descriptorFile {s : KernelState} {tid : Tid} {fd : Nat}
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile}
    (selected : s.external.current = some tid) (current : s.external.currentFileTable? = some table)
    (slot : table.descriptors.get? fd = some entry)
    (opened : s.external.openFiles.openFiles.get? entry.openFileId = some file) :
    descriptorFile? s tid fd = some file := by
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, selected, Option.bind_some,
    Option.bind_eq_some_iff] at current
  obtain ⟨task, found, tabled⟩ := current
  simp only [descriptorFile?, found, tabled, Option.bind_eq_bind, Option.bind_some, slot, opened]

theorem importCalm {T : FileTableId} (addr : BitVec 64) (count : Nat) :
    Calm T (Syscalls.Files.importUserIovecs addr count) :=
  calm_of_reads (Walk.Reads.importIovecs addr count) (KfSigkill.EvRegular.importIovecs addr count)

/-- Run the guarded vector body after each stack growth and finish the driver-release sweep. -/
theorem dispatch {T : FileTableId} {k : KernelData} {body : RawArguments → SysM Outcome}
    {nr : BitVec 64} {raw : RawArguments} {answers : List Answer} {cpu : CpuInfo} {r : Result}
    {G : KernelData → Prop}
    (route : catalog.lookup nr = some (fun a => growingStacks (body a)))
    (fit : Fit T k) (guard : G k)
    (grow : ∀ k id start count permissions kind, G k →
      G (StackGrowth.grow k id start count permissions kind))
    (one : ∀ {ctx : Context} {out : Outcome} {last : Context}, Fit T ctx.kernel → G ctx.kernel →
      (body raw).run ctx = .ok (out, last) →
      Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests :=
  execute_quiet route fit.clean (fun run => (growing_if grow one fit guard run).2) ran

end ProvableZdr.Gate.Proof.EngineProjectionCases.VectorIO
