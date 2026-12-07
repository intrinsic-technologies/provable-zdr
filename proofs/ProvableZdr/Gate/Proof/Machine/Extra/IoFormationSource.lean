import ProvableZdr.Gate.Proof.Machine.Extra.IoSendFormation
import ProvableZdr.Gate.Proof.Machine.Extra.IoConnectSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerSource

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.ChildExecPath

/-- Child-setup's two source projections at the reporter's pending status write.
The file-table row and the region table are both for the calling child. -/
def ReporterWriteSource (s : KernelState) : Prop :=
  ∀ {tid} (c : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
    childExecutable s tid ≠ some 4 → Engine.syscallNumber c.entry.context = 1 →
      FileFree c.task.space s.external ∧
      ∀ f, descriptorFile? s tid ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some f →
        ∀ sid, f.target ≠ .socket sid

/-- The source follows from the reporter's saved packet and region frame.
Its byte witness supplies the actual task's address space. -/
theorem reporterSource_of_marker {s : KernelState}
    (marker : ∀ {tid} (c : KernelData.PendingSyscall s.external tid), tid ≠ pid1 → childExecutable s tid ≠ some 4 →
      Engine.syscallNumber c.entry.context = 1 → ∃ p, p.statusFd < 8 ∧
        ChildTrack.MarkerWriteEntry s tid p c.entry ∧ ChildRegions s tid) : ReporterWriteSource s := by
  intro tid c child gate number
  obtain ⟨p,small,write,regions⟩ := marker c child gate number
  have found := (pendingSyscall_lookup c).2.1
  constructor
  · have byte := write.byte
    cases space : s.external.space? c.task.space with
    | none => simp [taskByte,found,space] at byte
    | some sp => exact ⟨sp,space,regions _ found _ space⟩
  · intro file atFd sid
    obtain ⟨id,entry,opened⟩ := write.file
    have fd : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = p.statusFd := by
      rw [BitVec.toNat_setWidth,write.fd,Nat.mod_eq_of_lt (by omega)]
    have live : (descriptorId s tid p.statusFd).bind s.external.openFiles.openFiles.get? = some (Llama2c.pipeFile p.status 1) := by
      rw [entry]; exact opened
    rw [fd] at atFd
    have same : descriptorFile? s tid p.statusFd = some (Llama2c.pipeFile p.status 1) := by
      simpa [descriptorFile?,descriptorId,Option.bind_assoc] using live
    cases Option.some.inj (atFd.symm.trans same)
    intro bad
    cases bad

private theorem writerSource {h} {s : KernelState} {tid} (c : KernelData.PendingSyscall s.external tid)
    (src : SourceFacts h s) (reporter : ReporterWriteSource s) (nr : Engine.syscallNumber c.entry.context = 1)
    (scope : tid = pid1 ∨ childExecutable s tid ≠ some 4) : FileFree c.task.space s.external := by
  by_cases parent : tid = pid1
  · subst tid
    rw [src.extra.prefixRest.bssValid.pid1Space _ (pendingSyscall_lookup c).2.1]
    exact Sub.PhaseWindows.ChildReadsIO.Space0Plain.of_prefix (src.extra.prefixData src.machine)
  exact (reporter c parent (scope.resolve_left parent) nr).1

/-- The formation theorem inside the history induction: all ten handler paths
use the current source record and the frames of this one raw reply. -/
theorem blockedOperandsAt {h s w tid answers r} (c : KernelData.PendingSyscall s.external tid)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (reporter : ReporterWriteSource s)
    (pending : s.external.pendingSyscall? tid = some c)
    (numbers : (Engine.syscallNumber c.entry.context).toNat ∈ ([0,1,2,19,20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (rows : IoRows s.external r.kernel) (sockets : IoSockets (Engine.syscallArguments c.entry.context) s.external r.kernel)
    (descs : IoDescriptions s.external r.kernel)
    {t wait} (row : r.kernel.task? tid = some t) (phase : t.phase = .blocked c.entry wait) :
    retainedFile r.kernel wait ∧
      (∀ sw, wait = .socket sw → r.kernel.sockets.socketWaitValid r.kernel.openFiles r.kernel.nextPidIdentity sw = true) ∧
      (∀ f, wait ≠ .socket (.vsock (.connect f))) ∧ Operands s tid c.entry r.kernel t wait := by
  have bound := src.extra.stop.ownership.2
  obtain ⟨⟨held,valid,args⟩,apart⟩ := blockedAt c inv src.machine pending numbers ran blocked rows descs row phase (by
    intro n a b site kernel
    cases n with
    | read =>
      cases readClassifies site with
      | readPipe => exact ⟨readPipe site,fun _ eq => nomatch eq⟩
      | readReceive => exact ⟨readReceiveAt site bound (fun parent => by
          subst parent; exact Pid1Prov.pendingReadSpan inv src c site.number),fun _ eq => nomatch eq⟩
    | write =>
      have space := writerSource c src reporter site.number
      cases writeClassifies site with
      | writePipe => exact ⟨writePipeAt site space,fun _ eq => nomatch eq⟩
      | writeSend => exact ⟨writeSendAt site (kernel ▸ sockets) bound space (fun child gate =>
          (reporter c child gate site.number).2),fun _ eq => nomatch eq⟩
    | readv =>
      obtain ⟨why,facts⟩ := readvFormation site
      exact ⟨facts,by cases why <;> exact fun _ eq => nomatch eq⟩
    | writev =>
      obtain ⟨why,facts⟩ := writevFormation site
      exact ⟨facts,by cases why <;> exact fun _ eq => nomatch eq⟩)
  exact ⟨held,fun sw eq => by subst wait; exact valid,apart,args⟩

/-- The terminal argument of io_resets: no raw descriptor is the blocked
connect socket. PID 1 cannot be both the caller and the blocked task. -/
private theorem apartChild {h s w tid id t e f} (safe : Llama2c.PrefixConfined engineElf)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (c : KernelData.PendingSyscall s.external tid)
    (row : s.external.task? id = some t) (phase : t.phase = .blocked e (.socket (.vsock (.connect f)))) : tid ≠ pid1 := by
  obtain rfl := connectOwner safe inv src row phase
  rintro rfl
  obtain ⟨_,before,calling⟩ := pendingSyscall_lookup c
  cases Option.some.inj (before.symm.trans row)
  cases calling.symm.trans phase

/-- Apartness for a particular row of the syscall catalog. -/
def ConnectCaseAt (number : BitVec 64) (s : KernelState) : Prop :=
  ∀ {tid} (c : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
    Engine.syscallNumber c.entry.context = number → ∀ g,
      Quiet.rawFile? s.external (Engine.syscallArguments c.entry.context) = some g → ∀ sid, g.target ≠ .socket sid

private theorem apartEngineNumber {s : KernelState} {n : BitVec 64} (mi : MachineInv s)
    (member : n.toNat ∈ ([0,1,2,19,20] : List Nat)) (other : n ≠ 1) : ConnectCaseAt n s := by
  intro tid c child num g raw sid
  apply engineRawApart mi c _ raw
  apply Classical.byContradiction
  intro gate
  exact other (num.symm.trans (gateIoIsWrite mi c child gate (num ▸ member)))

theorem readApart {s : KernelState} (mi : MachineInv s) : ConnectCaseAt 0 s := apartEngineNumber mi (by decide) (by decide)
theorem openApart {s : KernelState} (mi : MachineInv s) : ConnectCaseAt 2 s := apartEngineNumber mi (by decide) (by decide)
theorem readvApart {s : KernelState} (mi : MachineInv s) : ConnectCaseAt 19 s := apartEngineNumber mi (by decide) (by decide)
theorem writevApart {s : KernelState} (mi : MachineInv s) : ConnectCaseAt 20 s := apartEngineNumber mi (by decide) (by decide)

theorem writeApart {s : KernelState} (mi : MachineInv s) (reporter : ReporterWriteSource s) : ConnectCaseAt 1 s := by
  intro tid c child num g raw sid
  by_cases engine : childExecutable s tid = some 4
  · exact engineRawApart mi c engine raw sid
  rw [Quiet.rawFile_eq c.selected] at raw
  exact (reporter c child engine num).2 g raw sid

theorem connectApartAt {h s w tid} (safe : Llama2c.PrefixConfined engineElf) (c : KernelData.PendingSyscall s.external tid)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (reporter : ReporterWriteSource s)
    (listed : (Engine.syscallNumber c.entry.context).toNat ∈ ([0,1,2,19,20] : List Nat))
    {id t e f} (row : s.external.task? id = some t) (phase : t.phase = .blocked e (.socket (.vsock (.connect f))))
    {g} (raw : Quiet.rawFile? s.external (Engine.syscallArguments c.entry.context) = some g) (sid : SocketId) :
    g.target ≠ .socket sid := by
  have child := apartChild safe inv src c row phase
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with nr | nr | nr | nr | nr
  · exact readApart src.machine c child (BitVec.eq_of_toNat_eq nr) g raw sid
  · exact writeApart src.machine reporter c child (BitVec.eq_of_toNat_eq nr) g raw sid
  · exact openApart src.machine c child (BitVec.eq_of_toNat_eq nr) g raw sid
  · exact readvApart src.machine c child (BitVec.eq_of_toNat_eq nr) g raw sid
  · exact writevApart src.machine c child (BitVec.eq_of_toNat_eq nr) g raw sid

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
