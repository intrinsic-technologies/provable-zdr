import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Devices
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Files.MetadataEdge

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Installs

theorem quiet_limits {k u} (q : Quiet k u) : Files.writerLimits u = Files.writerLimits k := by
  simp only [Files.writerLimits, KernelData.process?, q.host, q.processes]

theorem fork_limits {k u} (frame : ForkRows.Frame k u) : Files.writerLimits u = Files.writerLimits k := by
  have init := frame.initGroup
  have host : u.hostFacts = k.hostFacts := by cases frame with
    | unchanged => rfl
    | allocated _ _ _ _ rows => exact rows.host
  simp only [Files.writerLimits, init, host]

theorem open_limits {k raw answers cpu r} (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    Files.writerLimits r.kernel = Files.writerLimits k := by
  obtain ⟨_, _, _, groups, _⟩ := Files.open_dispatch_process_tables ran
  simp only [Files.writerLimits, KernelData.process?, groups, Files.open_dispatch_hostFacts ran]

theorem device_limits {k u nr raw} (frame : Device nr raw k u) (net : OnlyVsockSockets k)
    (kind : nr = 33 ∨ nr = 293) : Files.writerLimits u = Files.writerLimits k := by
  obtain ⟨v, w, growth, body, tail⟩ := frame
  have sockets : OnlyVsockSockets v := growth.induct_state net (by
    intro k id st n region hit safe
    unfold StackGrowth.grow
    split <;> exact safe)
  refine (quiet_limits tail).trans (Eq.trans ?_ (quiet_limits growth.quiet))
  cases body with
  | dup edits =>
    rcases edits with rfl | ⟨table, caller, d, _, _, _, rfl | ⟨fd, es, released⟩⟩
    · rfl
    · rfl
    · have held := Quiet.releaseChecked (by exact fun id sock h => sockets id sock h) released
      exact (quiet_limits held).trans rfl
  | pipe edits =>
    rcases edits with q | ⟨mid, caller, fd1, fd2, f1, f2, pipes, q, _, rfl⟩
    · exact quiet_limits q
    · exact (show Files.writerLimits _ = Files.writerLimits mid from rfl).trans (quiet_limits q)
  | socket _ | arch _ => rcases kind with h | h <;> contradiction

theorem socket_limits {k raw answers cpu r} (ran : Syscalls.execute k 41 raw answers cpu = .ok r) :
    Files.writerLimits r.kernel = Files.writerLimits k := by
  have h := @dispatch_rel (R := fun v => Files.writerLimits v = Files.writerLimits k) (k := k) (nr := 41)
    (raw := raw) (answers := answers) (cpu := cpu) (result := r)
    (handler := Handler.returning fun a => Socket.Create.execute (.decode a)) (post := fun _ => True)
  apply (h rfl ?_ (fun prev q => (quiet_limits q).trans prev) ran).1
  intro last out accepted
  obtain ⟨_, body, _⟩ := returning_run accepted
  refine ⟨?_, trivial⟩
  exact socket_preserves (fun v => Files.writerLimits v = Files.writerLimits k)
    (fun _ _ _ old => old) (fun _ _ _ _ _ _ _ old => old) _ rfl body

def WriterReady (k : KernelData) : Prop :=
  ∃ limit, Files.writerLimits k = (.known true, some limit)

theorem WriterReady.transport {k u} (old : WriterReady k) (eq : Files.writerLimits u = Files.writerLimits k) :
    WriterReady u := by
  obtain ⟨lim, previous⟩ := old
  exact ⟨lim, eq.trans previous⟩

private theorem WriterReady.insert {k : KernelData} (h : WriterReady k) (pid resource limit) :
    WriterReady (k.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}) := by
  obtain ⟨lim, pair⟩ := h
  obtain ⟨identities, prior⟩ := Prod.mk.inj pair
  obtain ⟨group, found, lookup⟩ := Option.bind_eq_some_iff.mp prior
  unfold WriterReady Files.writerLimits
  rw [Procs.process?_modifyProcess]
  split
  · rename_i target
    rw [target, found]
    simp only [Option.map_some, Option.bind_some, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    split
    · exact ⟨limit, Prod.ext identities rfl⟩
    · exact ⟨lim, Prod.ext identities lookup⟩
  · exact ⟨lim, Prod.ext identities prior⟩

/-- The limit's value may change, including when the old-limit copy-out faults.
Both the identity-mapping setting and presence of init's file-size limit survive. -/
theorem prlimit_ready {k raw answers cpu r} (old : WriterReady k)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : WriterReady r.kernel := by
  have h := @dispatch_rel (R := WriterReady) (k := k) (nr := 302) (raw := raw)
    (answers := answers) (cpu := cpu) (result := r)
    (handler := Handler.returning fun a => growingStacks (Prlimit64.execute (.decode a))) (post := fun _ => True)
  apply (h rfl ?_ (fun prev q => prev.transport (quiet_limits q)) ran).1
  intro last out accepted
  obtain ⟨_, body, _⟩ := returning_run accepted
  refine ⟨?_, trivial⟩
  apply stack_retries (Q := fun _ v => WriterReady v) _ body
  intro c last value grown accepted
  exact prlimit_body (Φ := WriterReady) (fun copied h => h.transport (quiet_limits (Quiet.copy copied)))
    (fun _ pid resource limit h => h.insert pid resource limit) _ (old.transport (quiet_limits grown.quiet)) accepted

def writerLimitCalls : List Nat := [2, 33, 34, 41, 57, 293, 302]

theorem handler_writer_ready {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ writerLimitCalls)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : WriterReady r.kernel := by
  have old : WriterReady s.external := mi.file7.limits
  simp only [writerLimitCalls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq h] at ran
    exact old.transport (open_limits ran)
  · have edits := (devices (by simp [fieldReplyNumbers, h]) ran).1
    exact old.transport (device_limits edits mi.sockets (.inl (BitVec.eq_of_toNat_eq h)))
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq h] at ran
    apply old.transport
    rw [(pause_kernel call ran).1]
    rfl
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq h] at ran
    exact old.transport (socket_limits ran)
  · exact old.transport (fork_limits (ForkRows.pending mi call (BitVec.eq_of_toNat_eq h) ran).1)
  · have edits := (devices (by simp [fieldReplyNumbers, h]) ran).1
    exact old.transport (device_limits edits mi.sockets (.inr (BitVec.eq_of_toNat_eq h)))
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact prlimit_ready old ran

end ProvableZdr.Gate.Proof.KernelFrame
