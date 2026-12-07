import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.ProcessMappings

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private structure MapView (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  parent : u.space? ⟨0⟩ = k.space? ⟨0⟩
  cursor : k.backing.nextPage ≤ u.backing.nextPage
  bytes : ∀ p, p < k.backing.nextPage → ∀ j < BackingStore.pageSize, u.backing.read p j = k.backing.read p j
  free : VM.NoKvm u

private theorem MapView.modify {k u id} (v : MapView k u) (peer : id ≠ ⟨0⟩)
    (f : AddressSpace → AddressSpace) : MapView k (u.modifySpace id f) :=
  ⟨v.tasks, (TwoProcessFrame.modifySpace_peer u peer f).trans v.parent, v.cursor, v.bytes, ⟨v.free.files, v.free.vms⟩⟩

private theorem MapView.refl {k} (free : VM.NoKvm k) : MapView k k :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ _ _ => rfl, free⟩

private theorem MapView.fresh {k u id} (v : MapView k u) (peer : id ≠ ⟨0⟩) (a n perm) :
    MapView k (u.mapFreshPages id a n perm) := by
  refine ⟨v.tasks, (TwoProcessFrame.modifySpace_peer _ peer _).trans v.parent,
    Nat.le_trans v.cursor (Nat.le_add_right _ _), ?_, ⟨v.free.files, v.free.vms⟩⟩
  intro p low j bound
  apply Eq.trans _ (v.bytes p low j bound)
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate BackingStore.allocate KernelData.modifySpace
  exact VM.read_clearPages_outside {u.backing with nextPage := u.backing.nextPage + n}
    u.backing.nextPage n p j bound (fun inside => (Nat.not_le_of_lt (Nat.lt_of_lt_of_le low v.cursor)) inside.1)

private theorem protect {k sid} (free : VM.NoKvm k) (off : sid ≠ ⟨0⟩) (sp args choice) :
    MapView k (Memory.Mprotect.effect k sid sp args choice).kernel := by
  have old : MapView k k := .refl free
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact old
    | exact old.modify off _
    | exact (old.modify off _).modify off _
    | split

private theorem unmap {k sid sp} (free : VM.NoKvm k) (off : sid ≠ ⟨0⟩) (args)
    (choice : Memory.Munmap.Choice sp args) : MapView k (Memory.Munmap.effect k sid args choice).kernel := by
  have old : MapView k k := .refl free
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true, Effect.returning] <;>
    first | exact old | exact old.modify off _

private theorem peer_mapView {s tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : MapView s.external r.kernel := by
  have peer (t : Task) (found : s.external.currentTask? = some t) : t.space ≠ ⟨0⟩ := by
    exact (mi.peerPages.2.peers tid t child (by simpa only [KernelData.currentTask?, call.selected, Option.bind_some] using found)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : MapView s.external _ => v.free)
      (handler := Handler.returning fun raw => Memory.Mprotect.execute (.decode raw)) rfl _ ran
    intro last out ran
    obtain ⟨_, inner, _⟩ := Walk.returning_run ran
    exact mprotect_result_at (fun t sp ch found => protect mi.pid1.noKvm (peer t found) sp _ ch) inner
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : MapView s.external _ => v.free)
      (handler := Handler.returning fun raw => Memory.Munmap.execute (.decode raw)) rfl _ ran
    intro last out ran
    obtain ⟨_, inner, _⟩ := Walk.returning_run ran
    exact munmap_result_at (fun t sp ch found => unmap mi.pid1.noKvm (peer t found) _ ch) inner

  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : MapView s.external _ => v.free)
      (handler := Handler.returning fun raw => Memory.Brk.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    exact Procs.break_body_at (MapView.refl mi.pid1.noKvm)
      (fun t found _ f v => v.modify (peer t found) f)
      (fun t found _ a n p v => v.fresh (peer t found) a n p) inner

/-- A peer VM operation leaves the parent's space and every previously allocated byte intact. -/
theorem peer_mapping_storage {s tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ ∧
      ∀ p, p < s.external.backing.nextPage → ∀ off < BackingStore.pageSize,
        r.kernel.backing.read p off = s.external.backing.read p off :=
  let view := peer_mapView mi call child member ran
  ⟨view.parent, view.bytes⟩

/-- A memory-management syscall by a peer keeps the address space of PID 1. -/
theorem peer_mapping_space {s tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ :=
  (peer_mapView mi call child member ran).parent

/-- A child's mprotect, munmap or brk leaves all PID-1 user bytes at their original
addresses, including through partial failures, fresh allocations and the driver sweep. -/
theorem peer_mapping_gateByte {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (a : Nat) :
    Control.gateByte {s with external := r.kernel} a = Control.gateByte s a := by
  obtain ⟨parent, row, _, _, _⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace parent row
  have view := peer_mapView mi call child member ran
  have now : r.kernel.task? pid1 = some parent := by simpa only [KernelData.task?, view.tasks] using row
  simp only [Control.gateByte, now, row, bind, Option.bind, sid, view.parent]
  cases vm : s.external.space? ⟨0⟩ with
  | none => rfl
  | some sp =>
    cases mapped : sp.mappingAt? a with
    | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, bind, Option.bind]
    | some m =>
      cases back : m.backing with
      | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, bind, Option.bind, Option.map_none]
      | some pb =>
        have same := view.bytes pb (parent_page_below_cursor inv vm mapped back) (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide))
        simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, Option.map_some, bind, Option.bind, same]

end ProvableZdr.Gate.Proof.KernelFrame
