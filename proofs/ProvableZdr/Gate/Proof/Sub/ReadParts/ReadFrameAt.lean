import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Contracts.Wire.ReadCallClassification

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts.Wire Receive

private theorem callFile_lookup (e : Edge) (c : Call) :
    e.callFile c = (callFileId e c).bind e.before.external.openFiles.openFiles.get? := by
  cases d : e.decision <;> simp [Edge.callFile, callFileId, d, descriptorId, descriptorFile?, Option.bind_assoc] <;> rfl

/-- `KRel` keeps every connected vsock peer the wire observer reads. -/
private theorem peer_of_krel {s u : KernelState} {buf count : Nat} (rel : KRel buf count s.external u.external)
    {file : OpenFile} {peer : Nat × Nat} (seen : installed.vsock.peer s file = some peer) :
    installed.vsock.peer u file = some peer := by
  rw [LinuxLemmas.peer_eq] at seen ⊢
  change (do
    let a ← s.external.socketForTarget? file.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat, remote.port.toNat)) = some peer at seen
  change (do
    let a ← u.external.socketForTarget? file.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat, remote.port.toNat)) = some peer
  cases lk : s.external.socketForTarget? file.target with
  | none => simp [lk] at seen
  | some src =>
    obtain ⟨sid, tgt⟩ : ∃ sid, file.target = .socket sid := by
      cases h : file.target with
      | socket sid => exact ⟨sid, rfl⟩
      | _ => simp [h, KernelData.socketForTarget?] at lk
    have lookupSid : s.external.socket? sid = some src := by
      simpa [tgt, KernelData.socketForTarget?] using lk
    cases prot : src.protocolState with
    | vsock q =>
      cases q with
      | connected remote stream =>
        obtain ⟨sock', q', found', prot'⟩ := rel.extra.peers sid src remote stream lookupSid prot
        simp [lk, LinuxUser.Socket.vsockState?, prot] at seen
        simpa [tgt, KernelData.socketForTarget?, found', LinuxUser.Socket.vsockState?, prot'] using seen
      | _ => simp [lk, LinuxUser.Socket.vsockState?, prot] at seen

/-- A blocked PID 1 is not the current task (`KernelData.tasksValid`). -/
private theorem blocked_not_current {s : KernelState} (mi : MachineInv s) {task : Task} {entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    s.external.current ≠ some pid1 := by
  intro current
  obtain ⟨_, procs⟩ := mi.procs
  have valid := procs.tasks
  simp [KernelData.tasksValid, KernelData.currentTask?, current, found, phase] at valid

/-- The read-site step's kernel relation and events, and the entry and file of a wait it leaves
PID 1 blocked on. -/
theorem readSite_krel_at {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (pos : 0 < c.args.arg3.toNat) (hBss : ∀ i < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + i))
    (savedWait : ∀ {task : Task} {entry wait}, s.external.task? pid1 = some task →
      task.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
      ScalarReadWait (Read.Arguments.decode (Engine.syscallArguments entry.context)) wait) :
    KRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external ∧ es = [] ∧
    ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c → u.external.task? pid1 = some task →
      task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd := by
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr pos hBss ⊢
  subst pid
  subst nr
  have domain := inv.endpoint.refined.lifetime.domain
  cases d with
  | reply answers =>
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
    obtain ⟨found, phase, current⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨rel, _, esNil, _, outcome⟩ :=
      read_reply_bss_rel inv mi site current found phase domain step call rfl rfl hBss
    refine ⟨rel, esNil, fun ch task' entry' wait' hch found' phase' => ?_⟩
    rcases outcome with ⟨v, sel, _⟩ | ⟨t, wait, hT, hPh, _, _, argsEq, _, table, desc, ht, hd, href⟩
    · have user := sel.2
      simp [found', phase', Task.Phase.isUser] at user
    · obtain rfl : t = task' := Option.some.inj (hT.symm.trans found')
      obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (hPh.symm.trans phase')
      refine ⟨argsEq.symm, ?_⟩
      obtain ⟨table', desc', _, _, _, _, ht', hd', ofdEq, _⟩ := initial_session_socket hch rfl current
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      rw [href, ofdEq]
  | resume tid answers =>
    obtain ⟨owner, task, entry, wait, found, phase, number, arguments, _⟩ :=
      Contracts.Attempt.call_resume rfl call
    dsimp only at owner number arguments
    subst owner
    have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq number.symm
    obtain ⟨file, flags, shape⟩ := savedWait found phase zero
    let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
    let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
    have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
    subst arguments
    have hBss' : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i) := hBss
    have hBuf : Pid1BssAddress args.buffer.toNat := by
      have := hBss' 0 pos
      simpa using this
    obtain ⟨rel, _, esNil, _, _, outcome⟩ := read_resume_bss_rel (args := args) (it := it) inv mi site found
      blocked (blocked_not_current mi found phase) zero domain rfl rfl hBuf hBss' step
    refine ⟨rel, esNil, fun ch task' entry' wait' hch found' phase' => ?_⟩
    rcases outcome with ⟨t', hT, hPh⟩ | ⟨t', v, hT, hPh⟩
    · obtain rfl : t' = task' := Option.some.inj (hT.symm.trans found')
      obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (hPh.symm.trans phase')
      refine ⟨rfl, ?_⟩
      have held := hch.2.1
      simp only [callFileId, found, Task.heldWait, blocked, Option.bind_eq_bind, Option.bind_some] at held
      exact held
    · obtain rfl : t' = task' := Option.some.inj (hT.symm.trans found')
      rw [hPh] at phase'
      cases phase'
  | _ => cases call

/-- Recover the held open description and its connected peer at a blocked read. -/
theorem blocked_session_of_krel {s u : KernelState} {d es ch buf count entry} {task : Task} {c : Call}
    (rel : KRel buf count s.external u.external)
    (refs : ∀ wait, task.phase = Task.Phase.blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some (ch : SessionFd).ofd)
    (hch : ch.call installed ⟨s,d,u,es⟩ c) {wait}
    (phase : task.phase = .blocked entry wait) :
    Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd ∧
      ∃ file, u.external.openFiles.openFiles.get? ch.ofd = some file ∧
        installed.vsock.socketId file = some ch.socket ∧ installed.vsock.peer u file = some (3,5000) := by
  obtain ⟨args, refs⟩ := refs wait phase
  obtain ⟨_, ofd, file, hfile, sid, peer⟩ := hch
  rw [callFile_lookup, ofd] at hfile
  simp only [Option.bind_some] at hfile
  exact ⟨args, refs, file, by rw [rel.bss.openFiles]; exact hfile, sid, peer_of_krel rel peer⟩

end ProvableZdr.Gate.Proof.ReadParts
