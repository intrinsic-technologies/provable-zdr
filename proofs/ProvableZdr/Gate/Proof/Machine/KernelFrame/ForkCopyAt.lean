import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkStorage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.PrefixCore

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- A parent's backed page has the same readable byte in its duplicated address space. -/
private theorem fork_read {k : KernelData} (valid : ParentBssValid k) {sp addr}
    (space : k.space? ⟨0⟩ = some sp) {m : AddressSpace.Mapping} {p : Nat}
    (mapped : sp.mappingAt? addr = some m) (back : m.backing = some p) (low : p < k.backing.nextPage) :
    (sp.duplicate k.backing).1.readByte? (sp.duplicate k.backing).2 .read addr =
      sp.readByte? k.backing .read addr := by
  obtain ⟨target, copied, bytes⟩ := ForkCopy.mapping mapped back low (valid.noWipeOnFork sp space)
  simp only [AddressSpace.readByte?, AddressSpace.resolve, copied, mapped, back, Option.bind_some,
    Option.map_some, Option.pure_def, bind, Option.bind, bytes _ (Nat.mod_lt _ (by decide))]

theorem fork_child_bss_byte_of_mapping {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∀ a, Pid1BssAddress a → Extra.taskByte u tid a = Extra.taskByte s pid1 a := by
  obtain ⟨parent, sp, born, present, vm, after_, childSpace, store⟩ := fork_storage inv mi step seen child
  have space : s.external.space? ⟨0⟩ = some sp := valid.pid1Space parent present ▸ vm
  intro a bss
  obtain ⟨actual, m, p, got, mapped, back, _, _, low, _⟩ := valid.bssMapping _ bss
  cases Option.some.inj (got.symm.trans space)
  simp only [Extra.taskByte, present, vm, after_, childSpace, store, bind, Option.bind,
    fork_read valid space mapped back low]

theorem fork_child_bytes_of_mapping {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, Extra.taskByte u tid (a+j) = Extra.taskByte s pid1 (a+j) := by
  intro a n range j hj
  have bss : Pid1BssAddress (a+j) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at range
    rcases range with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> omega
  exact fork_child_bss_byte_of_mapping inv mi valid step seen child _ bss

theorem fork_child_bss_mapping_of_valid {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∀ t, u.external.task? tid = some t → ∀ a, Pid1BssAddress a →
      ∃ sp m pb, u.external.space? t.space = some sp ∧ sp.mappingAt? a = some m ∧
        m.backing = some pb ∧ m.kind = .privateAnonymous ∧ m.permissions.write = true ∧
        ∀ q, q ≠ a / BackingStore.pageSize → (sp.pages[q]?).bind (·.backing) ≠ some pb := by
  obtain ⟨parent, sp, born, present, vm, after_, childSpace, store⟩ := fork_storage inv mi step seen child
  have space : s.external.space? ⟨0⟩ = some sp := valid.pid1Space parent present ▸ vm
  intro t found a bss
  cases Option.some.inj (after_.symm.trans found)
  obtain ⟨actual, m, p, got, mapped, back, kind, write, low, _⟩ := valid.bssMapping a bss
  cases Option.some.inj (got.symm.trans space)
  obtain ⟨target, copied, _⟩ := ForkCopy.mapping mapped back low (valid.noWipeOnFork sp space)
  refine ⟨_, _, target, childSpace, copied, rfl, kind, write, ?_⟩
  have location : LinuxUserProofs.Memory.location (sp.duplicate s.external.backing).1 a =
      some (target, a % BackingStore.pageSize) := by
    simp [LinuxUserProofs.Memory.location, AddressSpace.resolve, copied]
  intro q different hit
  exact different (ForkCopy.duplicate_unique (valid.allocated sp space) (valid.unique sp space)
    q _ target hit (VM.location_backing_page location))

/-- Every measured code byte remains fetchable in the child's own address space. -/
theorem fork_child_code_of_mapping {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) : ∀ task, u.external.task? tid = some task → VM.CodeInSpace Img.image u.external task.space := by
  obtain ⟨parent, sp, born, present, vm, after_, childSpace, store⟩ := fork_storage inv mi step seen child
  have space : s.external.space? ⟨0⟩ = some sp := valid.pid1Space parent present ▸ vm
  obtain ⟨loaded, at0, code⟩ := inv.endpoint.refined.machine.space (Option.isSome_of_eq_some present)
  cases Option.some.inj (at0.symm.trans space)
  intro task found
  cases Option.some.inj (after_.symm.trans found)
  refine ⟨_, childSpace, ?_⟩
  intro x member
  obtain ⟨user, m, mapped, executable, before⟩ := code x member
  obtain ⟨p, back⟩ := LinuxUserProofs.Memory.backed_of_page_permissions (access := .execute) executable
  have loc : LinuxUserProofs.Memory.location sp x.1.toNat = some (p, x.1.toNat % BackingStore.pageSize) := by
    simp [LinuxUserProofs.Memory.location, AddressSpace.resolve, mapped, back]
  have low := valid.allocated sp space _ _ (VM.location_backing_page loc)
  obtain ⟨target, copied, bytes⟩ := ForkCopy.mapping mapped back low (valid.noWipeOnFork sp space)
  refine ⟨user, _, copied, ?_, ?_⟩
  · cases kind : m.kind <;> cases state : m.fileState <;>
      simpa only [AddressSpace.Mapping.pagePermissions, back, kind, state] using executable
  · simpa only [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, store, AddressSpace.resolve, mapped, copied, back,
      Option.bind_some, Option.map_some, bytes _ (Nat.mod_lt _ (by decide))] using before

end ProvableZdr.Gate.Proof.KernelFrame
