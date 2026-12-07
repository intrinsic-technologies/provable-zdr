import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFrame
import ProvableZdr.Gate.Contracts.BootEntry
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86.UserProcess X86Proofs

private theorem write_bit {m : AddressSpace.Mapping} (write : m.pagePermissions.write = true) :
    m.permissions.write = true := by
  unfold AddressSpace.Mapping.pagePermissions at write
  split at write <;> first | exact write | contradiction

/-- Each terminal REP store preserves all file pages. It emits no events,
performs no syscall, changes no descriptor and keeps the engine socket-free. -/
theorem terminal_scrub_edge {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ EdgeFacts installed ⟨s,.run i,u,[]⟩ ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have privatePages := inv.endpoint.refined.machine.privateWrites.disjoint
  obtain ⟨n,u,_,_,run,_,_,_,_,_,⟨m,atAddr,writable⟩,store,_⟩ := terminal_scrub_iteration inv active pc i
  obtain ⟨ref,_,id⟩ := inv.endpoint.refined.machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have space : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have selected : LinuxUserProofs.Memory.space s.external = ref.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, task, space]
  rw [selected] at atAddr
  have fileFrame := scrub_file_frame store (by
    intro page off location
    rw [selected] at location
    cases backing : m.backing with
    | none => simp [LinuxUserProofs.Memory.location, AddressSpace.resolve, atAddr, backing] at location
    | some p =>
      rw [Memory.location_of_mapping _ _ _ _ atAddr backing] at location
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj location)
      exact privatePages _ (id ▸ space) _ _ _ atAddr (write_bit writable) backing)
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot ok loaded =>
      have entry := (GateContract.bootEntry ok loaded).1
      rw [pc] at entry
      contradiction
    | @snoc h prev d _ es _ _ =>
      exact shape_after (inv.edges ⟨prev,d,s,es⟩ (by simp)).files
  rw [Memory.writeByte_eq] at store
  refine ⟨u,run,⟨onlyModelFile_of_frame shape fileFrame,inv.endpoint.sockets,?_,?_,?_,?_⟩,?_⟩
  · intro tid t sp ht hs exe fd f file id
    apply inv.endpoint.sockets tid t sp (by simpa only [store, KernelData.task?] using ht)
      (by simpa only [store, KernelData.space?] using hs) exe fd f
      (by simpa only [descriptorFile?,store,KernelData.task?,KernelData.fileTable?] using file) id
  · intro tty
    have same : u.external.tty? tty = s.external.tty? tty := by rw [store]; rfl
    cases found : s.external.tty? tty <;> simp [ttyWritten, same, found]
  · intro c call
    contradiction
  · intro tid impossible
    contradiction
  · rw [store]

end ProvableZdr.Gate.Proof.Cleanup
