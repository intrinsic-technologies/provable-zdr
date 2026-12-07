import ProvableZdr.Spec.Gate.Trace

/-! Chronological interpretation of the gate's completed syscalls and transport emissions.
The observer receives no oracle for an accepted request, expected ciphertext, or engine ending. -/
namespace ProvableZdr.Spec.Gate
open LinuxUser LinuxUserPrelude

def timespec (s : KernelState) (ptr : BitVec 64) : Option Nat := do
  let b ← memory s pid1 ptr.toNat 16
  let sec := little (b.extract 0 8)
  let ns := little (b.extract 8 16)
  guard (sec < 2^63 && ns < 1000000000)
  return sec * 1000000000 + ns

structure Attempt where
  /-- The edge at which the interpreter accepted this authenticated REQ. -/
  beginAt : Nat
  finishAt : Option Nat := none
  pipes : Array PipeId := #[]
  inputClosed : Bool := false
  setupFailed : Bool := false
  parentFailed : Bool := false
  t : Option Nat := none
  child : Option Tid := none
  killSleep : Bool := false
  kill : Option Int := none
  cleanupNeeded : Bool := false
  cleanupKilled : Bool := false
  waited : Option UInt32 := none
  waitFailed : Bool := false
  marker : Option ByteArray := none
  output : ByteArray := .empty
  drained : Bool := false
  releaseSleep : Bool := false
  /-- The frame being transmitted and the exact bytes that have left the session socket. -/
  emittedReply : Option (Frame × ByteArray) := none
  deriving Inhabited

structure Monitor where
  session : Session := {}
  active : Option Nat := none
  attempts : Array Attempt := #[]
  pos : Nat := 0
  sentBytes : Nat := 0
  fileBytes : Nat := 0
  truncateAttempted : Bool := false
  retryRemaining : Nat := 1000000000
  terminalKill : Bool := false
  valid : Bool := true

private def modifyAttempt (a : Monitor) (f : Attempt → Attempt) := match a.active with
  | some i => {a with attempts := a.attempts.modify i f}
  | none => a

private def feed (a : Monitor) (input : Input) : Monitor := Id.run do
  let s := step a.session input
  let mut b := {a with session := s}
  if let .sending f _ := a.session.phase then
    if let .sent _ := input then
      b := {b with sentBytes := 0}
      if f.kind == 0x82 then
        b := modifyAttempt b fun q => {q with finishAt := some a.pos}
        b := {b with active := none}
  if let .starting _ i := s.phase then
    if b.active.isNone then
      if i != a.attempts.size then return {b with valid := false}
      b := {b with active := some i, attempts := a.attempts.push {beginAt := a.pos}}
  return b

/-- The first returned fd identifies the newly allocated pipe, even if a later request reuses its number. -/
def createdPipe (e : Edge) (c : Call) : Option PipeId := do
  guard (c.nr == 293 && c.result == some 0)
  let fd := little (← memory e.after c.tid c.args.arg1.toNat 4)
  let f ← descriptorFile? e.after c.tid fd
  let .pipe p := f.target | none
  return p

private def requestStep (a : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) : Monitor := Id.run do
  let invalid := {a with valid := false}
  match c.nr with
  | 293 =>
    let .starting .. := a.session.phase | return invalid
    if q.pipes.size ≥ 3 || c.args.arg2 != 0x80000 then return invalid
    if n < 0 then return modifyAttempt a fun x => {x with setupFailed := true}
    let some id := createdPipe e c | return invalid
    return modifyAttempt a fun x => {x with pipes := x.pipes.push id}
  | 228 =>
    let .starting .. := a.session.phase | return invalid
    if !q.setupFailed && (q.pipes.size != 3 || !q.inputClosed) then return invalid
    let some t := timespec e.after c.args.arg2 | return feed a .fatal
    if n != 0 || c.args.arg1 != 1 then return feed a .clockError
    let b := modifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}
    return feed b (if q.setupFailed then .prepareFailed t else .startTime t)
  | 57 =>
    let .forking .. := a.session.phase | return invalid
    if n == 0 || q.t.isNone || q.child.isSome then return invalid
    let b := modifyAttempt a fun x => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := n < 0}
    return feed b (.forkResult (n > 0))
  | 230 =>
    let some t := q.t | return invalid
    let some (killAt, replyAt) := requestDeadlines t a.session.lifetimeMs | return invalid
    let some when := timespec e.before c.args.arg3 | return invalid
    if c.args.arg1 != 1 || c.args.arg2 != 1 then return invalid
    match a.session.phase with
    | .waitingToKill .. =>
      if when != killAt then return invalid
      if n == -4 then return a
      if n != 0 then return feed (modifyAttempt a fun x => {x with cleanupNeeded := true}) .fatal
      return feed (modifyAttempt a fun x => {x with killSleep := true}) (.wake when)
    | .waitingToReply .. =>
      if when != replyAt then return invalid
      if n == -4 then return a
      if n != 0 then return feed a .fatal
      return feed (modifyAttempt a fun x => {x with releaseSleep := true}) (.wake when)
    | _ => return invalid
  | 62 =>
    let some tid := q.child | return invalid
    if c.args.arg1 != BitVec.ofNat 64 tid.val || c.args.arg2 != 9 || q.kill.isSome ||
        q.waited.isSome || q.waitFailed then return invalid
    if q.cleanupNeeded then
      let b := modifyAttempt a fun x => {x with kill := some n, cleanupKilled := true}
      return feed {b with terminalKill := true} .fatal
    let .collecting .. := a.session.phase | return invalid
    if !q.killSleep then return invalid
    return modifyAttempt a fun x => {x with kill := some n}
  | 61 =>
    if n < 0 then return feed (modifyAttempt a fun x => {x with waitFailed := true}) .waitError
    let some tid := q.child | return invalid
    if n != Int.ofNat tid.val || c.args.arg1 != BitVec.ofNat 64 tid.val || c.args.arg3 != 0 then
      return feed a .fatal
    let some status := memory e.after pid1 c.args.arg2.toNat 4 | return invalid
    return modifyAttempt a fun x => {x with waited := some (UInt32.ofNat (little status))}
  | 0 =>
    let some f := e.callFile c | return a
    let .pipe id := f.target | return a
    if n == -4 then return a
    if n < 0 then return feed a .fatal
    let some status := q.waited | return invalid
    if c.args.arg3 == 0 then return invalid
    let some bytes := returnedBytes e c c.args.arg2 | return invalid
    if q.pipes[2]? == some id && q.marker.isNone && bytes.size ≤ 1 then
      return modifyAttempt a fun x => {x with marker := some bytes}
    if q.pipes[1]? != some id || q.drained then return invalid
    let some marker := q.marker | return invalid
    if n > 0 then return modifyAttempt a fun x => {x with output := x.output ++ bytes}
    let some k := q.kill | return invalid
    if k != 0 && k != -3 then return invalid
    return feed (modifyAttempt a fun x => {x with drained := true})
      (.engine status marker[0]? q.output)
  | 1 | 3 =>
    if c.nr == 3 && n < 0 && q.child.isSome && q.kill.isNone then
      if let .waitingToKill .. := a.session.phase then
        if let some f := e.callFile c then
          if let .pipe id := f.target then
            if (q.pipes[0]? == some id && decide f.Readable) ||
                ((q.pipes[1]? == some id || q.pipes[2]? == some id) && decide f.Writable) then
              return feed (modifyAttempt a fun x => {x with cleanupNeeded := true}) .fatal
    if q.t.isNone then
      if let some f := e.callFile c then
        if let .pipe id := f.target then
          if q.pipes[0]? == some id && decide f.Writable then
            if (n < 0 && n != -4) || (c.nr == 1 && n == 0 && c.args.arg3 != 0) then
              return modifyAttempt a fun x => {x with setupFailed := true}
            if c.nr == 3 && n == 0 then
              if q.inputClosed || !e.before.external.pipeHasWriter id || e.after.external.pipeHasWriter id then return invalid
              return modifyAttempt a fun x => {x with inputClosed := true}
    return a
  | _ => return a

private def fileStep (a : Monitor) (e : Edge) (c : Call) (n : Int) : Monitor := Id.run do
  match a.session.phase with
  | .creating .. =>
    if c.nr != 2 then return a
    let name := memory e.before pid1 c.args.arg1.toNat 3
    let good := name == some ("/m".toUTF8.push 0) && c.args.arg2 == 0x800c1 && c.args.arg3 == 0o444
    return feed {a with valid := a.valid && good, fileBytes := 0} (.fileResult (n ≥ 0))
  | .writing _ _ j =>
    let some f := e.callFile c | return a
    if f.target != .file 7 then return a
    if c.nr == 3 && j+1 == chunkCount && a.fileBytes == chunkSize j then
      return feed {a with fileBytes := 0} (.fileResult (n == 0))
    if c.nr != 1 || n == -4 then return a
    if c.args.arg3 == 0 then return {a with valid := false}
    if n < 0 then return feed a (.fileResult false)
    if n == 0 then return {a with valid := false}
    let some (.writeModel _ expected _) := a.session.actions.back? | return {a with valid := false}
    let stop := a.fileBytes + n.toNat
    let bytes := memory e.before pid1 c.args.arg2.toNat n.toNat
    let good := stop ≤ expected.size && f.offset == j * chunkSize 0 + a.fileBytes &&
      bytes == some (expected.extract a.fileBytes stop)
    let b := {a with valid := a.valid && good, fileBytes := stop}
    if stop == expected.size && j+1 < chunkCount then return feed {b with fileBytes := 0} (.fileResult true)
    return b
  | _ => return a

def acceptBytes (a : Monitor) (bs : ByteArray) : Monitor := Id.run do
  let .sending frame _ := a.session.phase | return {a with valid := false}
  let wire := frame.encode
  let stop := a.sentBytes + bs.size
  let b := {a with valid := a.valid && stop ≤ wire.size && bs == wire.extract a.sentBytes stop, sentBytes := stop}
  if frame.kind != 0x82 || bs.isEmpty then return b
  let some q := a.active.bind (a.attempts[·]?) | return {b with valid := false}
  let old := (q.emittedReply.map Prod.snd).getD .empty
  if old.size != a.sentBytes || q.emittedReply.any (fun prev => prev.1 != frame) then return {b with valid := false}
  return modifyAttempt b fun x => {x with emittedReply := some (frame, old ++ bs)}

def observe (model : Model) (a : Monitor) (e : Edge) : Monitor := Id.run do
  let mut a := a
  let c := e.call
  let file := c.bind (e.callFile ·)
  let peer := file.bind (model.vsock.peer e.before)
  for op in e.events.filterMap model.vsock.output do
    if let .stream id bs := op then
      if a.terminalKill || file.bind model.vsock.socketId != some id then a := {a with valid := false}
      else if peer == some (3,5000) then
        a := acceptBytes a bs
      else if peer != some (3,9000) then a := {a with valid := false}
  let (reqs, replies) := model.nsm.observe e
  if !reqs.isEmpty then
    let expected := match a.session.actions.back?, a.session.phase with
      | some (.attest b), .nsm _ => [b]
      | _, _ => []
    a := {a with valid := a.valid && reqs == expected && c.any (fun call => call.tid == pid1 && call.nr == 16)}
  for raw in replies do a := feed a (.nsm raw)
  let some c := c | return a
  let attempt := a.active.bind (a.attempts[·]?)
  if c.tid != pid1 then
    if c.nr == 62 then return {a with valid := false}
    if !attempt.any (fun q => q.child == some c.tid) then return {a with valid := false}
    if c.nr == 1 || c.nr == 20 then
      let engine := ((e.before.external.task? c.tid).bind (fun t => e.before.external.space? t.space)).bind (·.executable) == some 4
      let pipe := file.bind fun f => match f.target with | .pipe p => some p | _ => none
      let valid := attempt.any fun q =>
        pipe.isSome && (if engine then pipe == q.pipes[1]? else pipe == q.pipes[2]? && c.args.arg3 == 1)
      return {a with valid := a.valid && valid}
    return a
  if (c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) && attempt.isNone then return {a with valid := false}
  if c.nr == 62 && !attempt.any (fun q => q.kill.isNone && q.waited.isNone && !q.waitFailed &&
      (q.killSleep || q.cleanupNeeded) && c.args.arg2 == 9 && q.child.any (fun t =>
        c.args.arg1 == BitVec.ofNat 64 t.val &&
        (e.before.external.process? t.toProcessId).any (fun p => p.parentThread == some pid1))) then
    return {a with valid := false}
  if c.nr == 1 then
    if let some f := file then
      match f.target with
      | .pipe id =>
        if !attempt.any (fun q => q.pipes[0]? == some id && q.t.isNone) then return {a with valid := false}
      | .file _ =>
        let .writing .. := a.session.phase | return {a with valid := false}
      | _ => if peer.isNone then return {a with valid := false}
  if c.nr == 34 && (e.before.external.fileSystem.contents.get? 7).isSome && (!a.truncateAttempted || (match a.session.phase with | .paused => false | _ => true)) then
    return {a with valid := false}
  let some n := c.result | return a
  if c.nr == 2 && c.args.arg2 == 0x80201 then
    if let .retryTruncate := a.session.phase then return {a with valid := false}
    let name := memory e.before pid1 c.args.arg1.toNat 3
    let emptyFile := (e.after.external.fileSystem.contents.get? 7).any fun
      | .known len _ => len == 0
      | _ => false
    let terminal := match a.session.phase with | .truncating => a | _ => feed a .fatal
    let valid := terminal.valid && name == some ("/m".toUTF8.push 0) && (n < 0 || emptyFile)
    let next := {terminal with truncateAttempted := true, retryRemaining := 1000000000, valid}
    return feed next (.truncateResult (if n ≥ 0 then .done else if n == -2 then .absent else .retry))
  if let .retryTruncate := a.session.phase then
    if c.nr == 230 then
      let requested := timespec e.before c.args.arg3
      if c.args.arg1 != 1 || c.args.arg2 != 0 || requested != some a.retryRemaining then
        return {a with valid := false}
      if n == 0 then return feed a .retryWake
      if n != -4 then return {a with retryRemaining := 1000000000}
      let some rest := timespec e.after c.args.arg4 | return {a with valid := false}
      return {a with retryRemaining := rest, valid := a.valid && rest ≤ a.retryRemaining}
  if c.nr == 34 then
    if let .retryTruncate := a.session.phase then return {a with valid := false}
  if peer == some (3,5000) then
    if c.nr == 0 then
      if n == -4 then return a
      if n ≤ 0 then return feed a .eof
      let some bytes := returnedBytes e c c.args.arg2 | return {a with valid := false}
      return feed a (.wire bytes)
    if c.nr == 1 then
      let .sending frame _ := a.session.phase | return {a with valid := false}
      let complete := n == Int.ofNat frame.encode.size
      return feed {a with valid := a.valid && (!complete || a.sentBytes == frame.encode.size)} (.sent complete)
  if c.nr == 318 then
    return feed a (.draw ((returnedBytes e c c.args.arg1).getD .empty))
  if let some i := a.active then
    if let some q := a.attempts[i]? then return requestStep a q e c n
  return fileStep a e c n

def monitor (model : Model) (tr : Trace) : Monitor :=
  tr.edges.foldl (init := {}) fun a e => {(observe model a e) with pos := a.pos + 1}


structure SocketHistory where
  creations : Nat := 0
  live : Option Nat := none
  connected : Bool := false
  heartbeatWritten : ByteArray := .empty
  echo : ByteArray := .empty
  heartbeatClosed : Bool := false
  valid : Bool := true

/-- A successful socket acquisition has a role before any connect or stream emission. Entering
the second lifetime requires the first socket's one-byte echo and final close, in that order. -/
def socketHistory (model : Model) (tr : Trace) : SocketHistory :=
  tr.edges.foldl (init := {}) fun h e => Id.run do
    let mut h := h
    if let some c := e.call then
      if c.nr == 41 then
        let allowed := c.tid == pid1 && c.args.arg1 == 40 && c.args.arg2 == 0x80001 && c.args.arg3 == 0 &&
          h.live.isNone && (h.creations == 0 || (h.creations == 1 && h.heartbeatClosed))
        h := {h with valid := h.valid && allowed}
        if let some n := c.result then
          if n ≥ 0 then
            let id := (descriptorFile? e.after pid1 n.toNat).bind model.vsock.socketId
            h := {h with creations := h.creations+1, live := id, valid := h.valid && id.isSome, connected := false}
      if c.nr == 0 && c.tid == pid1 && h.creations == 1 && h.connected &&
          (e.callFile c).bind model.vsock.socketId == h.live && c.result.any (· > 0) then
        let bytes := returnedBytes e c c.args.arg2
        h := {h with echo := h.echo ++ bytes.getD .empty, valid := h.valid && h.heartbeatWritten == octets [0xb7] && bytes.isSome}
    for op in e.events.filterMap model.vsock.output do
      match op with
      | .connect id cid port flag =>
        let ok := e.actor == some pid1 && h.live == some id && !h.connected && !flag && cid == 3 &&
          ((h.creations == 1 && port == 9000) || (h.creations == 2 && port == 5000))
        h := {h with valid := h.valid && ok, connected := true}
      | .stream id bytes =>
        h := {h with valid := h.valid && e.actor == some pid1 && h.connected && h.live == some id}
        if h.creations == 1 then
          h := {h with heartbeatWritten := h.heartbeatWritten ++ bytes}
          h := {h with valid := h.valid && (h.heartbeatWritten.isEmpty || h.heartbeatWritten == octets [0xb7])}
      | .close id =>
        h := {h with
          valid := h.valid && e.actor == some pid1 && h.live == some id
          heartbeatClosed := h.heartbeatClosed || (h.creations == 1 && h.echo == octets [0xb7] &&
            h.heartbeatWritten == octets [0xb7]), live := none, connected := false}
      | .shutdown _ | .other => h := {h with valid := false}
    return h


end ProvableZdr.Spec.Gate
