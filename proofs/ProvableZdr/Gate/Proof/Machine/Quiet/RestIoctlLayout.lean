import ProvableZdr.Gate.Proof.Machine.Quiet.RestOutputStorage
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem ioctl_storage {k : KernelData} {raw answers cpu r}
    (pk : PrefixData k) (current : k.current = some pid1)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (bounds : ∀ i < 32, Pid1BssAddress (raw.arg3.toNat + i))
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : ImageStorage k r.kernel := by
  let args := Ioctl.Arguments.decode raw
  obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Ioctl.execute (.decode a))) rfl ran
  have frame := ImageStorage.growing_with (ctx := ⟨k,answers,[],none,cpu⟩) (op := Ioctl.execute args) (I := Transfers.IoctlSite args.descriptor.toNat)
    (some pid1) current site (fun _ id start n stack seen => seen.grow id start n stack.permissions stack.kind)
    (fun {ctx sid start count rem} data on seen failed => by
      have disjoint : PrefixTransfers.NsmWriteDisjoint (fun _ => False) ctx.kernel args.argument :=
        ⟨fun i h => ⟨bounds i h,id⟩,fun _ _ _ _ => id⟩
      exact ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.ioctlBody_start) (fun _ => False) (some pid1) args).grew
          data on ⟨seen,.inr disjoint⟩ failed)
    (fun {ctx final v} data on seen actual => by
      obtain ⟨_,_,same | ⟨start,equal,body⟩⟩ := Transfers.ioctl_result args seen actual
      · rw [same]; exact ⟨ImageStorage.same rfl rfl,data.noKvm⟩
      · have old := OutputStorage.start data on
        have kept := Procs.nsm_preserves_write (S := OutputStorage ctx.kernel) _ _ OutputStorage.write
          (fun _ prev => prev.same rfl rfl prev.valid.pid1Space rfl ⟨prev.free.files,prev.free.vms⟩) (equal ▸ old) body
        exact ⟨kept.image,kept.free⟩) pk wrapped
  exact (release frame.2) ▸ frame.1

/-- A measured ioctl can write the NSM response to user memory and append a
request to the log. Its output copies and stack retries keep the loaded image. -/
theorem ioctl_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 16) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    have obs := Contracts.Attempt.call_reply rfl seen
    rw [pid] at obs
    obtain ⟨ref,pending,num,raw,_⟩ := obs
    have number : Engine.syscallNumber ref.entry.context = 16 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    have writes := src.extra.pid1Writes.reply ref ref.selected pending
    rw [number] at writes
    change PrefixTransfers.NsmWriteDisjoint _ _ _ at writes
    rw [nr,raw] at ran
    exact ioctl_storage (src.extra.prefixData src.machine) ref.selected (ChildCases.ioctlSite src.machine ref number)
      (fun i below => (writes.1 i below).1) ran
  · obtain ⟨_,_,en,_,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat) (src.extra.stop.pid1_blocked_number (pid ▸ found) blocked)
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num,nr] at allowed
    exact ((by decide : 16 ∉ ([0,1,20,34,42,61,230] : List Nat)) allowed).elim

end ProvableZdr.Gate.Proof.QuietRest
