import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWritePass

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.RetryCopy
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Extra Extra.ChildTrack Sub.ChildExecPath LinuxUser.Syscalls
set_option quotPrecheck false
private abbrev RetryView := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View)
private abbrev RetryPacket := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet)
private abbrev RetryViewTables := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.tables)
private abbrev RetryPacketPure := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.pure_)
private abbrev RetryPacketGet := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.get_)
private abbrev RetryPacketAnswer := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.answer_)
private abbrev RetryPacketGap := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.gap_)
private abbrev RetryPacketInvalid := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.invalid_)
private abbrev RetryPacketInvariant := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.invariant_)
private abbrev RetryPacketBranch := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.branch_)
private abbrev RetryPacketBind := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.bind_)
private abbrev RetryPacketChange := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.change_)
private abbrev RetryPacketCurrent := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.packet_current)
private abbrev RetryPacketTask := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.packet_task)
private abbrev RetryPacketSignal := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.packet_signal)
private abbrev RetryOneBuffer := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.one_buffer)
private abbrev RetryPacketBlock := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.packet_block)
private abbrev RetryAccessFromView := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.access_from_view)
private abbrev RetryPacketOk := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.ok)
private abbrev RetryPacketGrows := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.grows)
private abbrev RetryViewSpaces := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.spaces)
private abbrev RetryViewBacking := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.backing)

private abbrev viewReady := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.ready)
private abbrev viewFree := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.clean)
private abbrev viewCtor := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.mk)

local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "Readers" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "Notify" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

local macro "marker_packet" : tactic => `(tactic|
  (try dsimp only) <;> first
  | with_reducible exact RetryPacketGet
  | with_reducible exact RetryPacketAnswer
  | with_reducible apply RetryPacketPure
  | with_reducible apply RetryPacketGap
  | with_reducible apply RetryPacketInvariant
  | with_reducible exact RetryPacketInvalid
  | with_reducible apply RetryPacketBranch
  | (with_reducible refine RetryPacketBind ?_ (fun _ => ?_))
  | split)

set_option maxHeartbeats 1600000 in
private theorem onePass {base sid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64)
    (readable : ∀ {k}, RetryView base sid k → VM.AccessOk k .read buf.toNat 1) :
    RetryPacket (RetryView base sid) (Pass f opened id [⟨buf.toNat, 1⟩] 1 0 false) := by
  have ofPipe : RetryPacket (RetryView base sid) (PipeOf id) := by
    rw [MarkerStorage.reporter_pipe_of]
    repeat' marker_packet
  have set (p : LinuxUser.Pipe) : RetryPacket (RetryView base sid) (SetPipe id p) :=
    RetryPacketChange _ (fun _ h => RetryViewTables h (safe := ⟨(viewReady h).root,(viewReady h).init,(viewReady h).actions⟩) (free := by first | exact ⟨(viewFree h).files,(viewFree h).vms⟩ | exact VM.noKvm_mapEpolls (viewFree h) _))
  have readers : RetryPacket (RetryView base sid) (Readers id) :=
    RetryPacketChange _ (fun _ h => RetryViewTables h (safe := ⟨(viewReady h).root,(viewReady h).init,(viewReady h).actions⟩) (free := by first | exact ⟨(viewFree h).files,(viewFree h).vms⟩ | exact VM.noKvm_mapEpolls (viewFree h) _))
  have notify (flag : Bool) : RetryPacket (RetryView base sid) (Notify id flag) := by
    rw [MarkerStorage.reporter_notify_after]
    apply RetryPacketBind readers
    intro x
    repeat' first | with_reducible exact RetryPacketGet | marker_packet
    exact RetryPacketChange _ (fun _ h => RetryViewTables h (safe := ⟨(viewReady h).root,(viewReady h).init,(viewReady h).actions⟩) (free := by first | exact ⟨(viewFree h).files,(viewFree h).vms⟩ | exact VM.noKvm_mapEpolls (viewFree h) _))
  have discardAnswer : RetryPacket (RetryView base sid) (discard readAnswer) :=
    RetryPacketBind RetryPacketAnswer (fun _ => RetryPacketPure ())
  -- lean-x86: the pass reads its copy outcome (`WriteChoice.read`) before the chunk loop.
  have choice (n : Nat) : RetryPacket (RetryView base sid) (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : RetryPacket (RetryView base sid) (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' marker_packet
    unfold Pipe.WriteChoice.read
    try dsimp +zetaHave only
    repeat' first | with_reducible exact peek _ | with_reducible exact discardAnswer | marker_packet
  rw [Contracts.Reply.pipe_write_pass_def]
  apply RetryPacketBind ofPipe
  intro pipe
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerWait
    ProvableZdr.Gate.Proof.Extra.ChildTrack.chunks_one) pipe false with chunks | chunks
  all_goals simp only [chunks, List.zipIdx, List.forIn_cons, List.forIn_nil, pure_bind, bind_assoc,
    Nat.zero_add, Nat.sub_zero, beq_self_eq_true, Bool.true_and, ↓reduceIte]
  all_goals repeat' first
    | with_reducible exact RetryPacketCurrent
    | with_reducible exact RetryPacketTask
    | with_reducible apply RetryPacketSignal
    | with_reducible exact discardAnswer
    | with_reducible exact choice _
    | with_reducible exact RetryOneBuffer buf readable _
    | with_reducible apply set
    | with_reducible apply notify
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.Packet.stop_) _ (by intro _ _ _ _ eq; cases eq)
    | with_reducible exact readers
    | with_reducible apply RetryPacketBlock
    | marker_packet



/-- With the marker byte readable, a scalar retry never requests stack growth.
Its kernel may notify pipe readers but keeps virtual and physical memory. -/
theorem body {s : KernelState} {tid t e file b opened id} {buf : BitVec 64} (was : s.external.task? tid = some t)
    (byte : taskByte s tid buf.toNat = some b) (fileAt : s.external.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe id) (mi : MachineInv s) (c : Context)
    (active : c.kernel = Extra.KernelStop.pipeRetryCaller s.external tid t e) :
    (∀ i a n rem, (Pipe.resumeWrite file [⟨buf.toNat,1⟩] 1 0).run c ≠ .error (.input (.grewStack i a n rem))) ∧
    ∀ {out last}, (Pipe.resumeWrite file [⟨buf.toNat,1⟩] 1 0).run c = .ok (out,last) →
      last.kernel.spaces = s.external.spaces ∧ last.kernel.backing = s.external.backing := by
  have initial : RetryView s.external t.space c.kernel := by
    rw [active]
    refine viewCtor rfl rfl ?_ ?_ ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    · intro q hit
      change (KernelData.setTask _ tid {t with phase := .syscall e}).task? tid = some q at hit
      simp only [task?_setTask,ite_true,Option.some.injEq] at hit
      subst q
      rfl
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) was
        (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have fileNow : c.kernel.openFiles.openFiles.get? file = some opened := active ▸ fileAt
  have pass := onePass (base := s.external) (sid := t.space) file opened id buf (fun view => RetryAccessFromView was byte view)
  have eq : (Pipe.resumeWrite file [⟨buf.toNat,1⟩] 1 0).run c =
      (Pass file opened id [⟨buf.toNat,1⟩] 1 0 false).run c := by
    unfold Pipe.resumeWrite
    rw [StateT.run_bind,Extra.KernelStop.held_pipe_run fileNow target,Contracts.Wire.ok_bind]
  rw [eq]
  exact ⟨fun _ _ _ _ => RetryPacketGrows pass initial,fun ran =>
    ⟨RetryViewSpaces (RetryPacketOk pass initial ran),RetryViewBacking (RetryPacketOk pass initial ran)⟩⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.RetryCopy
