import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedInterval
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentIsolation
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs

/-- Memory observable by PID 1 independently of which process occupies the processor. Only
offsets that its own mappings resolve to a backing page need to survive a peer operation. -/
structure ParentGuardMemory (k u : KernelData) : Prop where
  space : u.space? ⟨0⟩ = k.space? ⟨0⟩
  bytes : ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m pb, sp.mappingAt? a = some m →
    m.backing = some pb →
    u.backing.read pb (a % BackingStore.pageSize) = k.backing.read pb (a % BackingStore.pageSize)

namespace ParentGuardMemory

theorem of_tables {k u : KernelData} (spaces : u.spaces = k.spaces) (backing : u.backing = k.backing) :
    ParentGuardMemory k u :=
  ⟨congrArg (·.get? ⟨0⟩) spaces, fun _ _ _ _ _ _ _ => backing ▸ rfl⟩

theorem trans {k u v : KernelData} (first : ParentGuardMemory k u) (last : ParentGuardMemory u v) :
    ParentGuardMemory k v :=
  ⟨last.space.trans first.space, fun sp found a m pb mapped back =>
    (last.bytes sp (first.space.trans found) a m pb mapped back).trans (first.bytes sp found a m pb mapped back)⟩

theorem interval {a s tail} (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) a tail s)
    (kept : ∀ e ∈ tail, ParentGuardMemory e.before.external e.after.external) :
    ParentGuardMemory a.external s.external := by
  induction path with
  | nil => exact of_tables rfl rfl
  | cons _ _ _ ih => exact (kept _ List.mem_cons_self).trans (ih (fun e mem => kept e (.tail _ mem)))

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : ParentGuardMemory s.external u.external :=
  let stored := (KernelFrame.schedule mi step).stored
  of_tables stored.spaces stored.backing

theorem network {s u : KernelState} {sock event es} (step : Engine.step P s (.network sock event) = .next u es) :
    ParentGuardMemory s.external u.external :=
  let ⟨_, spaces, backing, _⟩ := network_child_tables step
  of_tables spaces backing

theorem peerRun {s u : KernelState} {i es} (mi : MachineInv s)
    (away : ¬Control.selected s) (isolated : KernelFrame.ParentIsolation s.external)
    (step : Engine.step P s (.run i) = .next u es) : ParentGuardMemory s.external u.external :=
  ⟨KernelFrame.peer_run_parent_space mi away step, fun sp found a m pb mapped back =>
    KernelFrame.peer_run_read_page mi away step (isolated sp found a m pb mapped back) _
      (Nat.mod_lt _ (by decide))⟩

/-- The retry walks already preserve every isolated non-file parent page. -/
theorem peerResume {s u : KernelState} {tid answers es} (mi : MachineInv s) (pk : PrefixData s.external)
    (other : tid ≠ pid1) (step : Engine.step P s (.resume tid answers) = .next u es)
    (spaces : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩)
    (isolated : KernelFrame.ParentIsolation s.external) : ParentGuardMemory s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, holds⟩ := AvoidRel.resume_with_parent_reads (Q := fun _ => True) pk ready
    (fun _ eq => (other eq).elim) (fun _ _ _ _ _ => Or.inl other) step
  refine ⟨spaces, ?_⟩
  intro sp found a m pb mapped back
  have kind := ParentBssValid.mapping_noFile (pk.bssValid.noFileRegions sp found) mapped
  have atParent : (s.external.space? ⟨0⟩).bind (·.mappingAt? a) = some m := by rw [found]; exact mapped
  exact ((holds other).page mi.peerPages.2 a m pb atParent kind back
    (isolated sp found a m pb mapped back)).2.2 _ (Nat.mod_lt _ (by decide))


/-- The parent task retains its address-space selector while the mapped physical bytes
are preserved. This also covers a short read ending before the requested length. -/
theorem memory_eq {h s w u} (inv : Invariant installed h s w) (mi : MachineInv s)
    (page : ParentGuardMemory s.external u.external)
    (task : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space)
    (a n : Nat) : memory u pid1 a n = memory s pid1 a n := by
  obtain ⟨t,found,_⟩ := mi.pid1.pid1Process.task
  have zero := inv.endpoint.refined.machine.images.taskSpace _ found
  rw [found,Option.map_some,zero] at task
  obtain ⟨t',now,zero'⟩ := Option.map_eq_some_iff.mp task
  simp only [memory,found,now,Option.bind_eq_bind,Option.bind_some,zero,zero',page.space]
  cases vm : s.external.space? ⟨0⟩ with
  | none => rfl
  | some sp =>
    have same (addr : Nat) := ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) sp addr (page.bytes sp vm addr)).2
    have samePrefix (n addr : Nat) : sp.readPrefix u.external.backing .read addr n =
        sp.readPrefix s.external.backing .read addr n := by
      induction n generalizing addr with
      | zero => rfl
      | succ n ih => simp only [AddressSpace.readPrefix,same,ih]
    simp only [Option.bind_some,samePrefix]

end ParentGuardMemory

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
