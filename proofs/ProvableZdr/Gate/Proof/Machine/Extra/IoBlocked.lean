import ProvableZdr.Gate.Proof.Machine.Extra.IoDispatch

/-! A read, write, open, readv or writev that blocks its caller. The rows, sockets, descriptions
and file system come from the I/O frames (`IoReplyFrames`, `IoFileSystem`, `PreExecUnmapped7`,
`IoConnectApart`); the installed wait's own facts are `IoBlockedOperands`. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Completing a blocked reply deselects the caller and at most refreshes its rseq flag. -/
theorem blocked_completion {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {es t}
    (out : r.outcome = .blocked) (row : r.kernel.task? tid = some t)
    (execs : u.external.pendingExecs.isEmpty = true)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    ∃ updated, u.external.task? tid = some updated ∧ updated.phase = t.phase ∧
      updated.robustHead = t.robustHead ∧ updated.process = t.process ∧ updated.space = t.space ∧
      updated.pendingSignals = t.pendingSignals ∧
      (∀ id, id ≠ tid → u.external.task? id = r.kernel.task? id) ∧
      u.external = {r.kernel with tasks := u.external.tasks, current := none} ∧
      ∃ e w, t.phase = .blocked e w := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done_
  split at done_ <;> try contradiction
  split at done_
  · rename_i exec
    cases done_
    have hit : r.kernel.pendingExecs.contains tid = true := by
      simp only [Bool.and_eq_true] at exec
      exact exec.1
    have none : r.kernel.pendingExecs.isEmpty = true := execs
    rw [Std.TreeMap.isEmpty_eq_false_of_contains hit] at none
    cases none
  · split at done_ <;> try contradiction
    rename_i task found
    split at done_ <;> try contradiction
    cases done_
    have eqt := Option.some.inj (row.symm.trans found)
    refine ⟨Rseq.scheduleRefresh t, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · change (r.kernel.modifyTask tid _).task? tid = _
      simp [task?_modifyTask, row]
    · intro id neq
      change (r.kernel.modifyTask tid _).task? id = _
      simp [task?_modifyTask, Ne.symm neq]
    · rw [eqt]; exact ⟨_, _, rfl⟩

/-- The wait installed at this state, using the frames of that same raw reply. -/
def IoBlockedOperandsAt (s : KernelState) : Prop :=
  ∀ {tid answers r} (call : KernelData.PendingSyscall s.external tid),
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat) →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    r.outcome = .blocked → IoRows s.external r.kernel →
    IoSockets (Engine.syscallArguments call.entry.context) s.external r.kernel →
    IoDescriptions s.external r.kernel →
    ∀ t wait, r.kernel.task? tid = some t → t.phase = .blocked call.entry wait →
      retainedFile r.kernel wait ∧
      (∀ sw, wait = .socket sw →
        r.kernel.sockets.socketWaitValid r.kernel.openFiles r.kernel.nextPidIdentity sw = true) ∧
      (∀ f, wait ≠ .socket (.vsock (.connect f))) ∧
      ((tid = pid1 ∨ childExecutable s tid ≠ some 4) →
        waitArgs {s with external := r.kernel} tid t call.entry wait ∧
        (tid ≠ pid1 → childWait call.entry wait) ∧ (tid = pid1 → ParentWaitArgs call.entry wait))

/-- A blocking read, write, open, readv or writev. -/
theorem io_blocked_reply_from_source {h s u w tid r answers es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (target : MachineInv u)
    (sites : IoSites h s) (frames : IoReplyFrames) (fs : IoFileSystem) (pre : PreExecUnmapped7At s) (apart : IoConnectApartAt s)
    (operands : IoBlockedOperandsAt s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨rows, socks, descs⟩ := frames call inv mi sites pending listed ran (by simp [out])
  have seed := io_seed stop descs socks rows.ident (io_resets stop descs socks (apart call pending listed))
  obtain ⟨current, old, phase⟩ := pendingSyscall_lookup call
  obtain ⟨others, peers, t, row, process, space, _, robust, pend, newPhase⟩ :=
    rows.caller tid call.task current old
  obtain ⟨updated, here, samePhase, sameRobust, sameProcess, sameSpace, samePending, rest, kernel, e, wait,
    blocked⟩ := blocked_completion out row target.childCalls.gate.noExec done_
  have entry : t.phase = .blocked call.entry wait := by
    rcases newPhase with same | ⟨e', w', was, now⟩
    · rw [same, phase] at blocked; cases blocked
    · rw [phase] at was
      cases was
      rw [now] at blocked
      cases blocked
      exact now
  obtain ⟨retained, valid, _, args⟩ := operands call pending listed ran out rows socks descs t wait row entry
  have inScope : (tid = pid1 ∨ childExecutable s tid ≠ some 4) → waitArgs u tid updated call.entry wait ∧
      (tid ≠ pid1 → childWait call.entry wait) ∧ (tid = pid1 → ParentWaitArgs call.entry wait) := by
    intro scope
    obtain ⟨a, c, p⟩ := args scope
    refine ⟨?_, c, p⟩
    apply waitArgs_of_mapped (s := {s with external := r.kernel}) _ _ a
    · rw [kernel, sameSpace]; rfl
    · intro sp _ pair _
      rw [kernel]; rfl
  exact io_blocked_formed (k := r.kernel) inv mi stop seed call updated (samePhase.trans entry) retained valid
    trivial inScope (sameRobust.trans robust) (sameProcess.trans process)
    (sameSpace.trans space) (by rw [samePending]; exact pend) kernel rows.ident rows.groups peers rows.exe
    (io_peer_files_at inv mi sites fs pre call pending listed ran) here (fun id neq => (rest id neq).trans (others id neq))

end ProvableZdr.Gate.Proof.Extra.KernelStop
