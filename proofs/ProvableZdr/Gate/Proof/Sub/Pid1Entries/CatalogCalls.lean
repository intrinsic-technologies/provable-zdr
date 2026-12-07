import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogTables
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessConnect

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Procs

theorem ioctl (q : FsContext → Prop) : RawRows q [16] := by
  intro h s w tid answers r call _ src _ member ran old
  have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  have site := ChildCases.ioctlSite src.machine call nr
  rw [nr] at ran
  apply of_table_eq _ old
  apply dispatch_table (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
  intro last out body
  exact (ioctl_body_preserves (S := Same s.external)
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) _ growth memory
    (fun _ h => h) rfl site body).1

theorem connect (q : FsContext → Prop) : RawRows q [42] := by
  intro h s w tid answers r call _ src _ member ran old
  have nr : Engine.syscallNumber call.entry.context = 42 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  rw [nr] at ran
  apply of_table_eq _ old
  apply dispatch_table (handler := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl _ ran
  intro last out body
  apply Walk.retry_exit (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (P := fun k => Same s.external k ∧ OnlyVsockSockets k)
    (Q := fun _ k => Same s.external k) _ _ ⟨rfl, src.machine.sockets⟩ body
  · intro k id addr n perm kind held
    unfold StackGrowth.grow
    split <;> exact held
  · intro ctx next value prior accepted
    refine ConnectCall.body_preserves (S := Same s.external) (Q := fun _ k => Same s.external k)
      (fun _ {_} h => h) ?_ ?_ _ prior accepted
    · rintro id st ctx last v held ⟨⟩
      exact held
    · intro file ctx last v held blocked
      obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame blocked
      rw [eq]
      exact held

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
