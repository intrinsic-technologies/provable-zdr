import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRead
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.PrefixResume

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Read the surviving mapping at PID 1's own space, whether the task is running or parked. -/
theorem ParentReads.gateByte {h s w u addr m pb sp} (frame : ParentReads s.external u.external)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (task : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space)
    (vm : s.external.space? ⟨0⟩ = some sp) (mapped : sp.mappingAt? addr = some m)
    (kind : m.kind.filePage? = none) (back : m.backing = some pb) (safe : IsolatedPage s.external pb) :
    Control.gateByte u addr = Control.gateByte s addr := by
  obtain ⟨parent, row, _, _, _⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace _ row
  rw [row, Option.map_some, sid] at task
  obtain ⟨next, now, nextSpace⟩ := Option.map_eq_some_iff.mp task
  obtain ⟨target, _, bytes⟩ := frame.page mi.peerPages.2 addr m pb (by simp [vm, mapped]) kind back safe
  obtain ⟨nextSp, nextVm, nextMap⟩ := Option.bind_eq_some_iff.mp target
  simp only [Control.gateByte, row, now, sid, nextSpace, vm, nextVm, bind, Option.bind,
    AddressSpace.readByte?, AddressSpace.resolve, mapped, nextMap, back, Option.map_some,
    bytes _ (Nat.mod_lt _ (by decide))]

/-- Isolation of the backing page is an additional input only when the specified address
has a read-only parent mapping. -/
def ReadOnlyIsolatedAt (k : KernelData) (a : Nat) : Prop :=
  ∀ sp m pb, k.space? ⟨0⟩ = some sp → sp.mappingAt? a = some m →
    m.backing = some pb → m.permissions.write = false → IsolatedPage k pb

theorem ParentReads.readable {h s w u a b} (frame : ParentReads s.external u.external)
    (inv : Invariant installed h s w) (mi : MachineInv s) (valid : ParentBssValid s.external)
    (task : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space)
    (read : Control.gateByte s a = some b) (readonly : ReadOnlyIsolatedAt s.external a) :
    Control.gateByte u a = some b := by
  obtain ⟨sp, m, pb, vm, mapped, back⟩ := readable_mapping inv mi read
  have kind := ParentBssValid.mapping_noFile (valid.noFileRegions sp vm) mapped
  apply Eq.trans (frame.gateByte inv mi task vm mapped kind back ?_) read
  cases perm : m.permissions.write with
  | true => exact isolated_of_writable inv mi vm mapped back perm
  | false => exact readonly sp m pb vm mapped back perm

/-- A peer retry preserves any source-readable parent byte. Writable pages are isolated
by the machine invariant. The extra witness is used only for read-only mappings. -/
theorem peer_resume_readable_byte {h s w u tid answers es addr b ctx} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (step : Engine.step P s (.resume tid answers) = .next u es)
    (shown : Control.scrubContext s = some ctx) (read : Control.gateByte s addr = some b)
    (readonly : ∀ sp m pb, s.external.space? ⟨0⟩ = some sp → sp.mappingAt? addr = some m →
      m.backing = some pb → m.permissions.write = false → IsolatedPage s.external pb) :
    Control.gateByte u addr = some b := by
  obtain ⟨_, _, t, entry, wait, _, _, found, blocked, _⟩ := (resume mi step).trace
  have peer : tid ≠ pid1 := by
    rintro rfl
    simp [Control.scrubContext, found, blocked] at shown
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨avoid, _, holds⟩ := AvoidRel.resume_with_parent_reads (Q := fun _ => True) pk ready
    (fun _ eq => (peer eq).elim) (fun _ _ _ _ _ => Or.inl peer) step
  exact (holds peer).readable inv mi pk.bssValid (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).pid1Space read readonly

end ProvableZdr.Gate.Proof.KernelFrame
