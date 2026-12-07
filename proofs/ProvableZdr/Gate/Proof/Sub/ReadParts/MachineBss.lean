import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Proof.ReadMachineHistory
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel

/-!
# The PID-1 BSS frame of a read at the read site

A PID-1 `read` completion (`.reply`) or wake (`.resume`) at the read site keeps every PID-1 BSS
byte outside the call's buffer `[arg2, arg2 + arg3)`.

The proof uses the generic BSS-avoidance relation (`AvoidRel`, `avoidRel_nonPid1Run`) with the
predicate "outside the buffer". The relation needs, for PID 1's pending or blocked `read`, the
range bound `arg2 + min arg3 maxRwCount ≤ 2^64`. That bound is the first conjunct of the saved
call's write bounds: `InvariantExtra.pid1Calls.pending` for a selected pending call, and
`Pid1Calls.blocked_bounds` for a blocked one, which `KernelStop` projects onto the wait
(`KernelStop.pid1_blocked_write_disjoint`). The rest of the read's own bound is the buffer itself.

`ReadBssFrame` adds `ModelFileReady` across the read when the buffer
avoids the descriptor word `[0x5510dc, 0x5510e0)`. Its proof places the buffer in PID 1's BSS
(`readSite_buffer_bss`: header reads fill `[0x44bfa8, 0x44bfb0)`, body reads `[0x4510c0, 0x5510d0)`)
and uses `read_reply_bss_rel` / `read_resume_bss_rel` (module `MachineBssRel`). The header case
needs PID 1's RSP at the issuing header read, `rsp_at_headerRead_of_archive`, taken
as the explicit premise `RspAtHeaderRead` until it lands.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts.Wire

/-- A `read` (number 0) write bound for one predicate, from the range bound of another and the
buffer's avoidance of the first. -/
private theorem read_write_bounds {P Q : Nat → Prop} {k : KernelData} {nr : BitVec 64}
    {raw : Syscalls.RawArguments} (zero : nr.toNat = 0)
    (old : AvoidRel.SyscallWriteDisjoint P k nr raw)
    (avoid : ∀ i < raw.arg3.toNat, ¬ Q (raw.arg2.toNat + i)) :
    AvoidRel.SyscallWriteDisjoint Q k nr raw := by
  unfold AvoidRel.SyscallWriteDisjoint at old ⊢
  rw [zero] at old ⊢
  exact ⟨old.1, avoid⟩

/-- PID 1's `read` at the read site keeps every PID-1 BSS byte outside `[arg2, arg2 + arg3)`.
Under exactly `ReadSiteSuccessor`'s hypotheses; covers `.reply` and `.resume`. -/
theorem readSite_bssFrame {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (_site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
      Control.gateByte u a = Control.gateByte s a := by
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr ⊢
  subst pid
  subst nr
  have src := inv.sourceFacts
  have pk := src.extra.prefixData src.machine
  let Q : Nat → Prop := fun a => ∀ i < cargs.arg3.toNat, a ≠ cargs.arg2.toNat + i
  have own : ∀ i < cargs.arg3.toNat, ¬ Q (cargs.arg2.toNat + i) := fun i hi q => q i hi rfl
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := Q) pk src.extra.noKvmDevice src.machine
    (fun i hd _ => by subst hd; simp [Edge.call] at call)
    (fun answers ref hd _ pend => by
      subst hd
      obtain ⟨ref', pend', nr', args', _⟩ := Contracts.Attempt.call_reply rfl call
      have same : ref = ref' := Option.some.inj (pend.symm.trans pend')
      subst same
      obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
      have bound := src.extra.pid1Calls.pending ref.task ref.entry found phase
      dsimp only at nr' args'
      rw [args'] at own
      exact read_write_bounds nr'.symm bound own)
    (fun answers task entry wait hd found phase => by
      subst hd
      obtain ⟨_, task', entry', wait', found', phase', nr', args', _⟩ :=
        Contracts.Attempt.call_resume rfl call
      obtain rfl := Option.some.inj (found.symm.trans found')
      obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans phase')
      have bound := Pid1Calls.blocked_bounds inv mi src.past task entry wait found phase
      dsimp only at nr' args'
      rw [args'] at own
      exact src.extra.stop.pid1_blocked_write_disjoint found phase
        (read_write_bounds nr'.symm bound own))
    step
  intro a range outside
  have q : Q a := by
    intro i hi eq
    omega
  exact rel.bytes pk a range q

/-! ## `ReadBssFrame`: the BSS frame with `ModelFileReady` -/

/-- `Sub.Pid1Stack.rsp_at_headerRead_of_archive` (`Sub/Pid1Stack/RspArchive.lean`), stated exactly.
An explicit premise until it lands. -/
def RspAtHeaderRead : Prop :=
  ∀ {h s w}, Invariant installed h s w → ∀ {pre post : List Edge} {issued : Edge},
    h = pre ++ issued :: post → Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
    (issued.before.regValue .rsp).toNat = 0x44bfa0

/-- The buffer `[arg2, arg2 + arg3)` of PID 1's read at the read site is nonempty and lies in
PID 1's BSS: a header read fills part of `[0x44bfa8, 0x44bfb0)` (RSP `0x44bfa0` at the issuing
header read), a body read part of `[0x4510c0, 0x5510d0)` (`ReadCursor`, `lengthOk`). -/
theorem readSite_buffer_bss (rsp : RspAtHeaderRead) {h s w d u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 0) :
    0 < c.args.arg3.toNat ∧ (∀ i < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + i)) ∧
    (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x44bfb0 ∨
      (0x4510c0 ≤ c.args.arg2.toNat ∧ c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510d0)) := by
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨pre, issued, p, base, copied, ch, last, pc, cursor, _, baseEq, arg2Eq, arg3Eq⟩ :=
    (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  have rem := cursor.remaining
  rw [arg2Eq, arg3Eq]
  cases p with
  | header =>
    obtain ⟨rest, split, user, _⟩ := last
    have r := rsp inv split user pc
    obtain rfl : base = (issued.before.regValue .rsp).toNat + 8 := baseEq
    simp only [ReadPart.capacity] at rem ⊢
    rw [r]
    exact ⟨by omega, fun i hi => ⟨by omega, by omega⟩, .inl (by omega)⟩
  | body t n =>
    obtain ⟨ok, _⟩ := cursor.header t n rfl
    have bound := accepted_length_le ok
    obtain rfl : base = 0x4510c0 := baseEq
    simp only [ReadPart.capacity] at rem ⊢
    exact ⟨by omega, fun i hi => ⟨by omega, by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-- A blocked PID 1 is not the current task (`KernelData.tasksValid`). -/
private theorem blocked_not_current {s : KernelState} (mi : MachineInv s) {task : Task} {entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    s.external.current ≠ some pid1 := by
  intro current
  obtain ⟨_, procs⟩ := mi.procs
  have valid := procs.tasks
  simp [KernelData.tasksValid, KernelData.currentTask?, current, found, phase] at valid

/-- The saved scalar receive of a blocked PID-1 read, from the machine history. -/
private theorem waitOrigin : ReadWaitOrigin :=
  readWaitOrigin_of (read_wait_iterator_of_peer_frame @reached_machineInv readWaitDescriptorRetained_of_fds
    read_wait_peer_frame) readWaitDescriptorRetained_of_fds

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
/-- PID 1's read at the read site keeps `ModelFileReady` when its buffer avoids the descriptor
word `[0x5510dc, 0x5510e0)`. Under `ReadSiteSuccessor`'s hypotheses plus `RspAtHeaderRead`. -/
theorem readSite_modelFileReady_of (rsp : RspAtHeaderRead) {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ∀ off, (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510dc ∨ 0x5510e0 ≤ c.args.arg2.toNat) →
      Receive.ModelFileReady s off → Receive.ModelFileReady u off := by
  obtain ⟨pos, hBss, _⟩ := readSite_buffer_bss rsp inv site call pid nr
  intro off apart
  have disj : ∀ i < c.args.arg3.toNat, ∀ j < 4, c.args.arg2.toNat + i ≠ 0x5510dc + j := by
    intro i hi j hj; omega
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr pos hBss disj ⊢
  subst pid
  subst nr
  have domain := inv.endpoint.refined.lifetime.domain
  cases d with
  | reply answers =>
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
    obtain ⟨found, phase, current⟩ := Contracts.Attempt.ref_task ref
    exact (read_reply_bss_rel inv mi site current found phase domain step call rfl rfl hBss).2.2.2.1 off disj
  | resume tid answers =>
    obtain ⟨owner, task, entry, wait, found, phase, number, arguments, _⟩ :=
      Contracts.Attempt.call_resume rfl call
    dsimp only at owner number arguments
    subst owner
    have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq number.symm
    obtain ⟨file, flags, shape, _, _⟩ := waitOrigin inv mi site found phase zero
    let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
    let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
    have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
    subst arguments
    have hBss' : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i) := hBss
    have hBuf : Pid1BssAddress args.buffer.toNat := by
      have := hBss' 0 pos
      simpa using this
    exact (read_resume_bss_rel (args := args) (it := it) inv mi site found blocked
      (blocked_not_current mi found phase) zero domain rfl rfl hBuf hBss' step).2.2.2.2.1 off disj
  | _ => cases call

/-- The BSS frame of PID 1's read at the read site. -/
def ReadBssFrame : Prop := ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    siteAt h s = .readFrame → Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = 0 →
    (∀ a, Pid1BssAddress a → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
        Control.gateByte u a = Control.gateByte s a) ∧
    (∀ off, (c.args.arg2.toNat + c.args.arg3.toNat ≤ 0x5510dc ∨ 0x5510e0 ≤ c.args.arg2.toNat) →
        Receive.ModelFileReady s off → Receive.ModelFileReady u off)

/-- `ReadBssFrame`, given the RSP fact at the header read. -/
theorem readBssFrame_of (rsp : RspAtHeaderRead) : ReadBssFrame :=
  fun inv mi site step call pid nr =>
    ⟨readSite_bssFrame inv mi site step call pid nr, readSite_modelFileReady_of rsp inv mi site step call pid nr⟩

end ProvableZdr.Gate.Proof.ReadParts
