import ProvableZdr.Spec.Gate.Statements

namespace ProvableZdr.Spec.Gate.Tests
open LinuxUser LinuxUserPrelude

#guard initLoaderAPI.isSome && vsockAPI.isSome && nsmAPI.isSome && installedModel.isSome
#guard gateElf.size == 359504 && engineElf.size == 107096
#guard qemuBoot.nrOpen == linuxNrOpen && (ktimeMax : Int) == Deadline.latest
#guard rootCapacityBytes == 7516192768

/-- Execute the production ELF's first instruction on the measured QEMU configuration. -/
private def firstInstruction : Bool := Id.run do
  let some model := installedModel | return false
  let .ok exe := readExecutable gateElf | return false
  unless model.nsm.validMinor qemuBoot.minor && decide (qemuBoot.choice.Possible exe) do return false
  let some s := sBoot model gateElf qemuBoot | return false
  unless s.external.current == some pid1 && s.external.tasks.size == 1 &&
    s.external.openFiles.openFiles.isEmpty &&
    s.external.currentTask?.any (fun t => t.credentials == Credentials.initCred) do return false
  match Engine.step P s (.run {}) with
  | .next _ _ => return true
  | _ => return false

#guard firstInstruction
#guard (deadlinePrefix ⟨2⟩ []).isNone
#guard !loaderDeathEvent (.exit pid1.toProcessId (.killed Signal.SIGSEGV true)) pid1

private def enterCall (s : KernelState) (tid : Tid) (nr : Nat) (args : List Nat) : KernelState :=
  let ctx := (Machine.ThreadContext.capture s).set .rax (BitVec.ofNat 64 nr)
  let ctx := ([.rdi, .rsi, .rdx, .r10, .r8, .r9].zip args).foldl
    (fun c (reg, n) => c.set reg (BitVec.ofNat 64 n)) ctx
  {s with external := s.external.modifyTask tid fun t => {t with phase := .syscall ⟨ctx⟩}}

private def tick (s : KernelState) (d : Decision) : Option KernelState :=
  match Engine.step P s d with | .next t [] => some t | _ => none

private def stepEdge (s : KernelState) (d : Decision) : Option Edge := do
  let .next after events := Engine.step P s d | none
  return ⟨s, d, after, events⟩

/-- Exercise clock_gettime at the last representable release and one ns later.
A successful kernel fork following overflow must be rejected by the monitor. -/
private def observedClockBounds : Bool := Id.run do
  let some model := installedModel | return false
  let some s := sBoot model gateElf qemuBoot | return false
  let addr := ((Machine.ThreadContext.capture s).get .rsp).toNat - 64
  let keys : Keys := ⟨.empty, .empty⟩
  let q : Attempt := {beginAt := 0, pipes := #[0,1,2], inputClosed := true}
  let a : Monitor := {active := some 0, attempts := #[q], session := {phase := .starting keys 0}}
  let sample := fun (ns : Nat) => stepEdge (enterCall s pid1 228 [1,addr])
    (.reply [.value (ns / 1000000000), .value (ns % 1000000000), .value 16])
  let lastStart := ktimeMax - 500200000000
  let some fits := sample lastStart | return false
  let some over := sample (lastStart + 1) | return false
  unless fits.call.bind (·.result) == some 0 && over.call.bind (·.result) == some 0 do return false
  let allowed := observe model a fits
  let terminal := observe model a over
  let some fork := stepEdge (enterCall over.after pid1 57 []) (.reply [.value 2]) | return false
  return allowed.valid && allowed.session.actions == #[.launch 0] &&
    terminal.valid && terminal.session.actions == #[.closeRequestFds, .truncateModel] &&
    terminal.attempts[0]!.child.isNone && terminal.attempts[0]!.kill.isNone &&
    terminal.session.frames.isEmpty && !(acceptBytes terminal (octets [0x5a])).valid &&
    fork.call.bind (·.result) == some 2 && !(observe model terminal fork).valid

#guard observedClockBounds

/-- Independently exercise sleep completion, even when a fixture supplies a waiting phase.
A request above KTIME_MAX cannot earn a kill or a release when the clamped timer fires. -/
private def timerCredit (release overflow : Bool) : Option Bool := do
  let some model := installedModel | none
  let s ← sBoot model gateElf qemuBoot
  let addr := ((Machine.ThreadContext.capture s).get .rsp).toNat - 64
  let start := if overflow then ktimeMax / 1000000000 * 1000000000 else ktimeMax - 500200000000
  let killAt := start + 499700000000
  let replyAt := start + 500200000000
  let requested := if release then replyAt else killAt
  let stamp : TimeSpec := ⟨BitVec.ofNat 64 (requested / 1000000000), requested % 1000000000⟩
  let k ← s.external.copyToUser addr stamp.encode
  let block ← stepEdge (enterCall {s with external := k} pid1 230 [1,1,addr,0]) (.reply [.ok])
  let now := stamp.toKtime.toNat
  let wake ← stepEdge block.after (.resume pid1 [.value (now / 1000000000), .value (now % 1000000000)])
  guard (wake.call.bind (·.result) == some 0)
  let keys : Keys := ⟨.empty,.empty⟩
  let phase := if release then Phase.waitingToReply keys 0 replyAt fail else .waitingToKill keys 0 killAt replyAt
  let a : Monitor := {active := some 0, attempts := #[{beginAt := 0, t := some start}], session := {phase}}
  let result := observe model (observe model a block) wake
  let q := result.attempts[0]!
  return result.valid == !overflow && q.killSleep == (!overflow && !release) &&
    q.releaseSleep == (!overflow && release)

#guard timerCredit false false == some true
#guard timerCredit false true == some true
#guard timerCredit true false == some true
#guard timerCredit true true == some true

private def childId : Tid := ⟨2⟩

/-- Fork from the real boot and follow the release's setresgid/setresuid sequence. -/
private def droppedChild : Option KernelState := do
  let some model := installedModel | none
  let boot ← sBoot model gateElf qemuBoot
  guard (boot.external.hostFacts.descriptorCeiling == .known 1048576 &&
    (boot.external.process? pid1.toProcessId).any (fun p => (List.range RLIM_NLIMITS).all fun i =>
      (p.limits.get? i).any fun lim => lim.soft == RLIM_INFINITY && lim.hard == RLIM_INFINITY))
  let parent ← tick (enterCall boot pid1 57 []) (.reply [.value childId.val])
  let mut child ← tick parent (.schedule childId)
  for nr in [119, 117] do
    child ← tick (enterCall child childId nr [65534, 65534, 65534]) (.reply [.value 0])
    guard ((Machine.ThreadContext.capture child).get .rax == 0)
  return child

private def childNofile : Bool := Id.run do
  let some child := droppedChild | return false
  let addr := ((Machine.ThreadContext.capture child).get .rsp).toNat - 64
  let some kernel := child.external.copyToUser addr (Syscalls.Prlimit64.encode (fixedLimit 5)) | return false
  let before := enterCall {child with external := kernel} childId 302 [0, RLIMIT_NOFILE, addr, 0]
  let some after := tick before (.reply [.value 0]) | return false
  return (Machine.ThreadContext.capture after).get .rax == 0 &&
    (after.external.process? childId.toProcessId).any (fun p =>
      (p.limits.get? RLIMIT_NOFILE).any fun lim => lim.soft == 5 && lim.hard == 5)

#guard childNofile

private def childExecEntry : Option KernelState := do
  let child ← droppedChild
  let addr := ((Machine.ThreadContext.capture child).get .rsp).toNat - 128
  let kernel ← child.external.copyToUser addr ("/engine".toUTF8.push 0).toList
  return enterCall {child with external := kernel} childId 59 [addr, 0, 0]

private def execCredentials : Bool := Id.run do
  let some entered := childExecEntry | return false
  let some installed := tick entered (.reply (Syscalls.Execve.answers qemuBoot.choice)) | return false
  let some task := installed.external.task? childId | return false
  let launch := Llama2c.deployment qemuBoot.limits (bootRoot gateElf qemuBoot.minor) [] []
  return (installed.external.space? task.space).bind (·.executable) == some 4 &&
    task.credentials == launch.credentials

#guard execCredentials

/-- Exercise actual exec, exit and wait4 edges. The empty status/output drains and the
release sleep are supplied as the monitor postconditions of this predicate-level fixture. -/
def fatalLoaderReply : Bool := Id.run do
  let some entered := childExecEntry | return false
  let packet := Syscalls.Execve.answers qemuBoot.choice ++ [.error .ENOMEM]
  let retire := List.replicate 6 [Decision.schedule childId, .reply []]
  let tr := trace entered ([.schedule childId, .reply packet] ++ retire.flatten)
  let some last := tr.edges.getLast? | return false
  let mut dead := last.after
  if dead.external.notifyingChild.isSome then
    let .next notified _ := Engine.step P dead (.reply [.ok, .value 0, .value 0]) | return false
    dead := notified
  let some parent := tick dead (.schedule pid1) | return false
  let addr := ((Machine.ThreadContext.capture parent).get .rsp).toNat - 64
  let reap := enterCall parent pid1 61 [childId.val, addr, 0, 0]
  let core := (parent.external.process? childId.toProcessId).bind (·.coreDumped)
  let dumpAnswer : List Syscalls.Answer := if core.isNone then [.flag false] else []
  let some reaped := tick reap (.reply (List.replicate 9 (.value 0) ++ dumpAnswer ++ [.ok])) | return false
  if (Machine.ThreadContext.capture reaped).get .rax != BitVec.ofNat 64 childId.val then return false
  let some status := memory reaped pid1 addr 4 | return false
  let q : Attempt := {
    beginAt := 0, child := some childId, waited := some (UInt32.ofNat (little status))
    marker := some .empty, drained := true, releaseSleep := true}
  return decide (LoaderDeathFor tr q) && !decide (LoaderDeathFor tr {q with child := some pid1}) &&
    !decide (LoaderDeathFor tr {q with output := octets [1]})

private def inputWriterPreserved : Bool :=
  let files := (∅ : Std.TreeMap OpenFileId OpenFile compare).insert 2 (Llama2c.pipeFile 1 0)
    |>.insert 3 (Llama2c.pipeFile 0 1)
  let joint : KernelData := {openFiles := {nextOpenFile := 4, openFiles := files}}
  let child : ChildKernel.Child :=
    ⟨childId, {process := childId.toProcessId, phase := .user}, {}, {}, Llama2c.descriptors, FsContext.empty⟩
  let closed := {joint with openFiles.openFiles := files.erase 3}
  (projectKernel child joint 2 0 1).pipeHasWriter 0 && !(projectKernel child closed 2 0 1).pipeHasWriter 0

#guard inputWriterPreserved

private def partialReply : Bool := Id.run do
  let f : Frame := ⟨0x82, octets [1,2,3]⟩
  let a : Monitor := {active := some 0, attempts := #[{beginAt := 0}], session := {phase := .sending f .paused}}
  let first := acceptBytes a (f.encode.extract 0 1)
  let second := acceptBytes first (f.encode.extract 1 3)
  return first.valid && first.attempts[0]!.emittedReply == some (f, f.encode.extract 0 1) &&
    second.valid && second.attempts[0]!.emittedReply == some (f, f.encode.extract 0 3)

#guard partialReply

private def syscallEdge (target : OpenTarget) (nr : Nat) (args : List Nat) (result : Int) : Edge := Id.run do
  let task : Task := {process := pid1.toProcessId, phase := .user}
  let empty : KernelData := {}
  let s := Machine.initialState P {empty with
    current := some pid1, tasks := empty.tasks.insert pid1 task
    processes := empty.processes.insert childId.toProcessId {parentThread := some pid1}
    spaces := empty.spaces.insert ⟨0⟩ {}, fileTables := empty.fileTables.insert ⟨0⟩ Llama2c.descriptors
    openFiles := {nextOpenFile := 1, openFiles := empty.openFiles.openFiles.insert 0 ⟨target, 0, 0⟩}}
  let after := ((Machine.ThreadContext.capture s).set .rax (BitVec.ofInt 64 result)).install s
  return ⟨enterCall s pid1 nr args, .reply [], after, []⟩

private def observedTransfers : Bool := Id.run do
  let some model := installedModel | return false
  let q : Attempt := {beginAt := 0, pipes := #[0,1,2], kill := some 0, waited := some 0, marker := some .empty}
  let a : Monitor := {active := some 0, attempts := #[q]}
  let output := fun count => observe model a (syscallEdge (.pipe 1) 0 [0,0,count] 0)
  let wrong := output 0
  let eof := output 1
  let writing : Monitor := {session := {phase := .writing .empty ⟨.empty, .empty⟩ 0}}
  let modelWrite := fun count n => observe model writing (syscallEdge (.file 7) 1 [0,0,count] n)
  let failed := modelWrite 1 (-28)
  return !wrong.valid && !wrong.attempts[0]!.drained && eof.valid && eof.attempts[0]!.drained &&
    !(modelWrite 0 0).valid && !(modelWrite 1 0).valid && failed.valid &&
    (match failed.session.phase with | .sending f _ => f == fail | _ => false)

#guard observedTransfers

private def observedKills : Bool := Id.run do
  let some model := installedModel | return false
  let q : Attempt := {beginAt := 0, pipes := #[0,1,2], child := some childId, t := some 0}
  let withAttempt := fun q => ({
    active := some 0, attempts := #[q]
    session := {phase := .waitingToKill ⟨.empty,.empty⟩ 0 499700000000 500200000000}} : Monitor)
  let send := fun a => observe model a (syscallEdge (.pipe 0) 62 [childId.val,9] 0)
  let awake := withAttempt {q with killSleep := true}
  let deadline := send {awake with session := {phase := .collecting ⟨.empty,.empty⟩ 0 500200000000}}
  let closed := observe model (withAttempt q) (syscallEdge (.pipe 0) 3 [0] (-5))
  let cleanup := send closed
  let bytes := syscallEdge (.pipe 0) 1 [0,0,1] 1
  let emission := {bytes with events := [.socketOutput 0 (.stream [0x5a])]}
  return deadline.valid && !deadline.terminalKill && !(send deadline).valid &&
    !(send (withAttempt q)).valid && !(send (withAttempt {q with killSleep := true, waited := some 0})).valid &&
    cleanup.valid && cleanup.terminalKill && cleanup.attempts[0]!.cleanupKilled &&
    !(send cleanup).valid && !(observe model cleanup emission).valid

#guard observedKills

/-- Cut at actual SIGKILL delivery while the child is still in /init, before wait4. -/
private def cutBeforeWait : Bool := Id.run do
  let some child := droppedChild | return false
  let some parent := tick child (.schedule pid1) | return false
  let entered := enterCall parent pid1 62 [childId.val, Signal.SIGKILL]
  let tr := trace entered [.schedule pid1, .reply [], .schedule childId]
  let q : Attempt := {beginAt := 0, pipes := #[0,1,2], child := some childId, killSleep := true}
  let some run := childProjection tr q | return false
  let some cleanup := childProjection tr {q with killSleep := false, cleanupKilled := true} | return false
  return q.waited.isNone && run.tid == childId && run.jointStart.isNone && run.steps.isEmpty &&
    cleanup.tid == childId && cleanup.jointStart.isNone && cleanup.steps.isEmpty

#guard cutBeforeWait

private def stagedExit : Bool := Id.run do
  let status := ExitStatus.killed Signal.SIGSEGV true
  let event := Event.exit childId.toProcessId status
  let empty := Machine.initialState P {}
  let dying := {empty with external.processes := empty.external.processes.insert childId.toProcessId {groupExit := some status}}
  let stage : Edge := ⟨empty, .reply [], dying, []⟩
  let terminal := {stage with events := [event]}
  let wrong := {stage with events := [.exit childId.toProcessId (.killed Signal.SIGKILL false)]}
  return replayEvents childId true [stage] [terminal] && !replayEvents childId false [stage] [terminal] &&
    !replayEvents childId true [stage] [wrong] && !replayEvents childId true [terminal] [stage] &&
    replayEvents childId false [stage, terminal] [terminal] &&
    !replayEvents childId false [stage, terminal] [terminal, terminal]

#guard stagedExit

end ProvableZdr.Spec.Gate.Tests
