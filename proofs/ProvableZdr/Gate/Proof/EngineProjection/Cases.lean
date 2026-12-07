import ProvableZdr.Gate.Proof.EngineProjection.Reply
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointStops
import ProvableZdr.Gate.Proof.EngineProjection.ExitGroupHead
import ProvableZdr.Gate.Proof.EngineProjection.ReadReplyStop
import ProvableZdr.Gate.Proof.EngineProjection.ReadvDispatch
import ProvableZdr.Gate.Proof.EngineProjection.WriteDispatch
import ProvableZdr.Gate.Proof.EngineProjection.WritevDispatch
import ProvableZdr.Gate.Proof.EngineProjection.OpenReplyStop
import ProvableZdr.Gate.Proof.EngineProjection.BreakReply
import ProvableZdr.Gate.Proof.EngineProjection.ReplyPosition
import ProvableZdr.Gate.Proof.EngineProjection.RunHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath
import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Stop
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Sub.GenModel.Facts

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Extra.EngineReplay

abbrev Result (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Step.Result → Prop
  | .next u es => ChildFacts h w ⟨s,d,u,es⟩
  | .reject => True
  | .gap g => g.isEnvironment = true ∨ StopReplay h s d (.gap g)
  | .brokenInvariant why => StopReplay h s d (.brokenInvariant why)

/-- Reflect a non-environment gap of the selected engine instruction on its solo prefix. -/
theorem runGap {h s w tid i g} (inv : Invariant installed h s w)
    (safe : Llama2c.PrefixConfined engineElf) (selected : s.external.current = some tid)
    (image : EngineAt s tid) (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (step : Engine.step P s (.run i) = .gap g) :
    StopReplay h s (.run i) (.gap g) :=
  runGapReplayFromRecord Sub.ChildExec.imageStepFrame inv inv.sourceFacts safe selected image retry
    (Sub.KfFields.archiveEnd_of_source inv inv.sourceFacts image) step

open ProvableZdr.Gate.FrameProofs LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM in
/-- The standalone child's identical munmap would stop at lean-x86's tagged-address gap
(`Munmap.taggedAddress`) before reading even the empty packet, so the matched call's arguments are
not valid only without their tag bits. -/
theorem matchedMunmapUntagged {s : KernelState} {tid loaded solo past}
    (safe : Llama2c.PrefixSafe loaded tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (call : KernelData.PendingSyscall s.external tid) (other : KernelData.PendingSyscall solo.external tid)
    (pending : solo.external.pendingSyscall? tid = some other) (entry : other.entry = call.entry)
    (number : Engine.syscallNumber call.entry.context = Munmap.number) :
    Munmap.validOnlyUntagged (Munmap.Arguments.decode (Engine.syscallArguments call.entry.context)) = false := by
  cases tagged : Munmap.validOnlyUntagged (Munmap.Arguments.decode (Engine.syscallArguments call.entry.context))
  · rfl
  · exfalso
    have body : (Outcome.returns <$> Munmap.execute
        (Munmap.Arguments.decode (Engine.syscallArguments call.entry.context))).run
        ⟨solo.external,[],[],none,profileCpu⟩ = .error (.gap Munmap.taggedAddress) := by
      unfold Munmap.execute
      rw [tagged]
      rfl
    have raw : Syscalls.execute solo.external Munmap.number (Engine.syscallArguments call.entry.context) []
        profileCpu = .error (.gap Munmap.taggedAddress) :=
      runOutcome_release_error _ _ _ _ body
    rw [← number,← entry] at raw
    obtain ⟨_,eq⟩ := soloInputError safe hist live other pending raw
    cases eq

/-- The signed joint offset at the source discharges the final stopped-packet case. -/
theorem replyStopOfPositions (positions : FilePosition.RawRows [0,1,19,20]) {h s w answers result} (inv : Invariant installed h s w)
    (safe : Llama2c.PrefixConfined engineElf) (turn : engineTurn s (.reply answers) = true)
    (step : Engine.step P s (.reply answers) = result) (stopped : ¬ Quiet.SafeResult result) :
    StopReplay h s (.reply answers) result := by
  apply stoppedReplyOfMatched inv safe turn step stopped
  intro i q run joint b req weights loaded past solo rec cur origin launch prefixSafe matched noExit source image call other pending soloAt entry remaining
  by_cases read : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Read.number
  · have eof := Sub.KfFields.archiveEnd_of_source inv inv.sourceFacts image rfl rec cur origin launch
    exact (stopped (step ▸ readSafe inv inv.sourceFacts image prefixSafe matched.history.admitted noExit
      source call pending read eof)).elim
  by_cases write : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Write.number
  · exact (stopped (step ▸ writeSafe inv inv.sourceFacts rec cur origin launch prefixSafe matched noExit
      source image call pending write)).elim
  by_cases writev : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Writev.number
  · exact (stopped (step ▸ writevSafe inv inv.sourceFacts rec cur origin launch prefixSafe matched noExit
      source image call pending writev)).elim
  by_cases readv : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Readv.number
  · exact (stopped (step ▸ readvSafe inv inv.sourceFacts rec cur origin launch prefixSafe matched noExit
      source image call pending readv)).elim
  by_cases opened : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Open.number
  · exact (stopped (step ▸ openSafe inv inv.sourceFacts image rec cur launch call pending opened)).elim
  by_cases group : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.ExitGroup.number
  · exact (stopped (step ▸ exitGroupSafe inv image call pending group)).elim
  by_cases close : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Close.number
  · exact (stopped (step ▸ closeSafe inv image call pending close)).elim
  by_cases seek : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Files.Lseek.number
  · have three := remaining.2 (congrArg BitVec.toNat seek)
    have eof := Sub.KfFields.archiveEnd_of_source inv inv.sourceFacts image rfl rec cur origin launch
    exact (stopped (step ▸ FilePosition.seekSafe inv image call pending seek three eof
      (FilePosition.atSource positions inv))).elim
  by_cases brk : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Memory.Brk.number
  · exact (stopped (step ▸ breakSafe inv image prefixSafe matched.history.admitted noExit source
      call other pending soloAt entry brk
      (matchedCapFloor inv safe rec cur launch matched noExit source call other))).elim
  by_cases unmap : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Memory.Munmap.number
  · have untagged := matchedMunmapUntagged prefixSafe matched.history.admitted noExit call other soloAt entry unmap
    exact (stopped (step ▸ munmapSafe inv image call pending unmap untagged)).elim
  by_cases anon : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Memory.Mmap.number ∧
      LinuxUser.Syscalls.Memory.Mmap.supported (LinuxUser.Syscalls.Memory.Mmap.Arguments.decode
        (Engine.syscallArguments call.entry.context)) = true
  · exact (stopped (step ▸ anonMapSafe inv image prefixSafe matched.history.admitted noExit source
      call other pending soloAt entry anon.1 anon.2
      (matchedCapFloor inv safe rec cur launch matched noExit source call other))).elim
  by_cases mmap : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Memory.Mmap.number
  · have eof := Sub.KfFields.archiveEnd_of_source inv inv.sourceFacts image rfl rec cur origin launch
    exact (stopped (step ▸ checkpointMapSafe inv image call pending mmap (fun supported => anon ⟨mmap,supported⟩) eof)).elim
  by_cases protect : Engine.syscallNumber call.entry.context = LinuxUser.Syscalls.Memory.Mprotect.number
  · have supported := matchedProtectSupported image prefixSafe matched.history.admitted noExit source
      call other soloAt entry protect
    exact (stopped (step ▸ mprotectSafe inv image call pending protect supported)).elim
  have nums := remaining.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  rcases nums with n | n | n | n | n | n | n | n | n | n | n | n
  all_goals first
    | exact ((read (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((write (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((opened (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((close (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((seek (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((mmap (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((protect (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((unmap (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((brk (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((readv (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((writev (BitVec.eq_of_toNat_eq n)).elim)
    | exact ((group (BitVec.eq_of_toNat_eq n)).elim)

/-- A stopped reply must be reproducible on the live solo prefix. -/
theorem replyStop {h s w answers result} (inv : Invariant installed h s w)
    (safe : Llama2c.PrefixConfined engineElf) (turn : engineTurn s (.reply answers) = true)
    (step : Engine.step P s (.reply answers) = result) (stopped : ¬ Quiet.SafeResult result) :
    StopReplay h s (.reply answers) result := by
  exact replyStopOfPositions FilePosition.rawTransfers inv safe turn step stopped

theorem project {h s w d} (inv : Invariant installed h s w) (turn : engineTurn s d = true)
    (safe : Llama2c.PrefixConfined engineElf) (stdio : ∀ c : Child, c.At s.external → PairedDescriptors c s.external) :
    Result h s w d (Engine.step P s d) := by
  have src := inv.sourceFacts
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [engineTurn,actor,cur] at turn
    | some tid =>
      have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,cur] using turn
      cases hs : Engine.step P s (.run i) with
      | next u es => exact acceptedRun inv src turn hs
      | reject => trivial
      | brokenInvariant why => exact (runNotBroken src.machine cur image.1 why hs).elim
      | gap g =>
        cases env : g.isEnvironment with
        | true => exact .inl env
        | false => exact .inr (runGap inv safe cur image (Sub.GenModel.trapRetryUser tid i) hs)
  | reply answers =>
    cases hs : Engine.step P s (.reply answers) with
    | next u es => exact acceptedReply inv turn safe stdio hs
    | reject => trivial
    | gap g =>
      cases env : g.isEnvironment with
      | true => exact .inl env
      | false => exact .inr (replyStop inv safe turn hs (by simp [Quiet.SafeResult,env]))
    | brokenInvariant why => exact replyStop inv safe turn hs (by simp [Quiet.SafeResult])
  | schedule tid =>
    have okay := schedule_of_source tid inv src
    cases hs : Engine.step P s (.schedule tid) with
    | next u es => exact acceptedSchedule inv src turn hs
    | reject => trivial
    | gap g => exact .inl (hs ▸ okay : Quiet.SafeResult (.gap g))
    | brokenInvariant why => exact (hs ▸ okay : Quiet.SafeResult (.brokenInvariant why)).elim
  | resume tid answers =>
    have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor] using turn
    rw [src.extra.replay.rejectResume safe image.1 image.2]
    trivial
  | trigger _ _ | network _ _ | externalPipeEnd _ | reapExternal _ => simp [engineTurn,actor] at turn

end ProvableZdr.Gate.Proof.EngineProjectionCases
