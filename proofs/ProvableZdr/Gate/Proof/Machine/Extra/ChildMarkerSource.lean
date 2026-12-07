import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPark
import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs

/-- The saved write packet, its caller word and its physical source in this
child's own address space. The same statement applies when a retry has parked. -/
structure MarkerWriteEntry (s : KernelState) (tid : Tid) (p : AttemptChannels) (entry : SyscallEntry) : Prop where
  rip : entry.returnPoint.rip = 0x400170
  fd : (Engine.syscallArguments entry.context).arg1.toNat = p.statusFd
  buffer : (Engine.syscallArguments entry.context).arg2 = entry.context.get .rsp + 0x1e8
  count : (Engine.syscallArguments entry.context).arg3 = 1
  byte : taskByte s tid (Engine.syscallArguments entry.context).arg2.toNat = some (UInt8.ofNat (entry.context.get .rbp).toNat)
  caller : taskBytes s tid (entry.context.get .rsp).toNat (leBytes 8 0x405dd2)
  file : ∃ id, descriptorId s tid p.statusFd = some id ∧ s.external.openFiles.openFiles.get? id = some (Llama2c.pipeFile p.status 1)

/-- The reporter's measured write wrapper ties its syscall to the incarnation's
status pipe. All register and byte facts refer to the same saved context. -/
theorem markerWriteEntry {s : KernelState} {tid p j entry} (held : Holds rules tid p (.reporter j) s)
    (saved : SavedOperands s tid p)
    (atTask : taskResume? s tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩)
    (number : Engine.syscallNumber entry.context = 1) : MarkerWriteEntry s tid p entry := by
  let r : Resume := ⟨true,entry.returnPoint.rip.toNat,entry.context⟩
  change taskResume? s tid = some r at atTask
  have pc : r.pc = 0x400170 := reporter_entry .write rfl held atTask rfl
    (by change (Engine.syscallNumber entry.context).toNat = _; rw [number]; rfl)
  have wr : r.pc ∈ ChildService.write.wrapper.pcs := pc ▸ (by decide : 0x400170 ∈ ChildService.write.wrapper.pcs)
  have args := (saved.markerArgs r atTask).2.2 wr
  have opened := (SetupChannels.of_row held.2.1 atTask).status
  have lookup : ((descriptorId s tid p.statusFd).bind s.external.openFiles.openFiles.get?) = some (Llama2c.pipeFile p.status 1) := by
    simpa [descriptorId,descriptorFile?,Option.bind_assoc] using opened
  refine ⟨BitVec.toNat_inj.mp pc,saved.reporterFd r atTask (pc ▸ (by decide : 0x400170 ∈ reporterFdPcs)),args.1,args.2,
    (saved.markerByte r atTask).2 wr,saved.reporterReturn r atTask _ ChildService.write.member (.inl wr),?_⟩
  cases h : descriptorId s tid p.statusFd with
  | none => rw [h] at lookup; contradiction
  | some id => exact ⟨id,rfl,by simpa [h] using lookup⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
