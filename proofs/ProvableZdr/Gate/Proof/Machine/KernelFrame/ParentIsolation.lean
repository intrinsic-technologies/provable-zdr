import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkIsolation
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Isolation of every backed parent mapping, including read-only ELF pages. -/
def ParentIsolation (k : KernelData) : Prop :=
  ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m pb, sp.mappingAt? a = some m →
    m.backing = some pb → IsolatedPage k pb

theorem ParentIsolation.readonly {k} (iso : ParentIsolation k) (a : Nat) : ReadOnlyIsolatedAt k a :=
  fun sp m pb vm mapped back _ => iso sp vm a m pb mapped back

theorem ParentIsolation.boot {b s} (loaded : sBoot installed gateElf b = some s) : ParentIsolation s.external := by
  intro sp vm a m pb mapped back
  have backing : VM.backingPage sp a = some pb := by simp [VM.backingPage, mapped, back]
  obtain ⟨d, row, found⟩ := VM.backingPage_page backing
  have low := (Control.PrivateBacking.boot loaded sp vm).allocated (a / BackingStore.pageSize) pb
    (by simp [← Std.TreeMap.get?_eq_getElem?, row, found])
  exact ⟨PeerPagesOmit.boot loaded pb, low, Control.ParentBackingDisjoint.boot loaded sp vm a m pb mapped back⟩

/-- A positive fork separates every parent backing page from the newborn. The only
source isolation input is disjointness from file pages. -/
theorem ParentIsolation.fork {h s w u es answers args} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (valid : ParentBssValid s.external) (files : Control.ParentBackingDisjoint s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) : ParentIsolation u.external := by
  obtain ⟨pt, original, born, parent, source, newborn, childVm, backing, rows⟩ :=
    fork_storage_rows inv mi step seen child
  intro sp vm a m pb map back
  have before := rows.space.symm.trans vm
  have excluded := fork_child_omits_parent_page inv mi valid step seen child before map back
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro other t off found
    obtain rfl := rows.onlyPeer other t off found
    cases Option.some.inj (newborn.symm.trans found)
    exact ⟨rows.freshSpace, excluded _ newborn⟩
  · rw [backing]
    exact Nat.lt_of_lt_of_le (parent_page_below_cursor inv before map back)
      (CallSetup.fork_preserves_allocated original s.external.backing).1
  · simpa only [rows.files] using files sp before a m pb map back

/-- The common transport when the parent's space survives and the kernel frame
accounts for the origin of peer and file pages. -/
theorem ParentIsolation.of_frame {k u} (old : ParentIsolation k) (frame : PageFrame k u)
    (parent : u.space? ⟨0⟩ = k.space? ⟨0⟩) : ParentIsolation u :=
  fun sp vm a m pb mapped back => (old sp (parent.symm.trans vm) a m pb mapped back).of_pageFrame frame

theorem ParentIsolation.peer_run {s u i es} (mi : MachineInv s) (old : ParentIsolation s.external)
    (inactive : ¬ Control.selected s) (step : Engine.step P s (.run i) = .next u es) : ParentIsolation u.external :=
  old.of_frame ((KernelFrame.run mi step).pages mi.peerPages.2) (peer_run_parent_space mi inactive step)

theorem ParentIsolation.schedule {s u tid es} (mi : MachineInv s) (old : ParentIsolation s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : ParentIsolation u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have stored := (KernelFrame.schedule mi step).stored
  exact old.of_frame (PageStep.schedule ready step mi.peerPages.2)
    (congrArg (·.get? ⟨0⟩) stored.spaces)

theorem ParentIsolation.network {s u socket event es} (old : ParentIsolation s.external)
    (step : Engine.step P s (.network socket event) = .next u es) : ParentIsolation u.external := by
  obtain ⟨tasks, spaces, backing, _⟩ := network_child_tables step
  have files := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileSystem)
    (EngineProjection.network_view step)
  exact old.of_frame (.of_tables spaces files (fun _ t found => ⟨t, by simpa only [KernelData.task?, tasks] using found, rfl⟩)
    (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)) (congrArg (·.get? ⟨0⟩) spaces)

end ProvableZdr.Gate.Proof.KernelFrame
