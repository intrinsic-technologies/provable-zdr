import ProvableZdr.Gate.Proof.Machine.Extra.FileOffsets
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem FileOffsets.trans {a b c} (ab : FileOffsets a b) (bc : FileOffsets b c) : FileOffsets a c := by
  intro id
  obtain ⟨before,first⟩ := ab id
  obtain ⟨after,second⟩ := bc id
  refine ⟨after,?_⟩
  rw [second,first]
  cases a.openFiles.get? id <;> rfl

/-- All seek routes retain their description's target and status. A successful
seek records the new offset before the caller returns and signals are delivered. -/
theorem seek_reply_step {h s u tid answers es r}
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 8 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let R := fun (k : KernelData) => k = {s.external with openFiles := k.openFiles} ∧
    FileOffsets s.external.openFiles k.openFiles ∧ VM.NoKvm k
  have update {k : KernelData} {id f} (old : R k) (hit : k.openFiles.openFiles.get? id = some f) (n : Nat) :
      R (k.setOpenFileOffset id f n) := by
    refine ⟨?_,old.2.1.trans (FileOffsets.set hit n),VM.noKvm_setOpenFileOffset old.2.2 id f n (old.2.2.files _ _ hit)⟩
    rw [old.1]; rfl
  have which : catalog.lookup 8 = some (Handler.returning fun raw =>
      Files.Lseek.execute (Files.Lseek.Arguments.decode raw)) := rfl
  have kept : R r.kernel := Walk.returning_noKvm (R := R) ⟨rfl,FileOffsets.refl _,mi.pid1.noKvm⟩
    (fun h => h.2.2) which (Procs.Seek.body_preserves update _) ran
  obtain ⟨last,raw,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release which ran
  unfold Handler.returning at raw
  rw [StateT.run_map] at raw
  cases body : (Files.Lseek.execute (Files.Lseek.Arguments.decode (Engine.syscallArguments call.entry.context))).run
      ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ with
  | error why => rw [body] at raw; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [body] at raw
    obtain ⟨returned,_⟩ := Prod.mk.inj (Except.ok.inj raw)
    symm at returned
    apply return_files_step stop mi noStart call returned .refl _ _ finish
    · rw [kept.1]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · have seed := stop_of_file_offsets stop r.kernel.openFiles kept.2.1
      have pipes := congrArg KernelData.pipes kept.1
      have sockets := congrArg KernelData.sockets kept.1
      change r.kernel.pipes = s.external.pipes at pipes
      change r.kernel.sockets = s.external.sockets at sockets
      simpa only [withReturnFiles,pipes,sockets] using seed

end ProvableZdr.Gate.Proof.Extra.KernelStop
