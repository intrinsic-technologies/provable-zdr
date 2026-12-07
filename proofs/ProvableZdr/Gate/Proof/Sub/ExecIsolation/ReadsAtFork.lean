import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReadsSink
import ProvableZdr.Gate.Proof.Sub.ChildExec.AllocatedPipe
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeOrigins
import ProvableZdr.Gate.Contracts.Descriptors.Pipes
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.Attempt.Derive

/-!
# PID 1 holds a read end of the output pipe at the pending fork (`Pid1ReadsAtFork`)

`pid1ReadsAtFork_of` proves `Pid1ReadsAtFork` through PID 1's descriptor ledger
(`Sub.Pid1OpenSites.pid1FdLedger`), in three steps:

* the output `pipe2`: `orderedPipeAllocations_at_fork` gives the edge `o` that
  recorded slot 1 of the active attempt, and the ledger after `o` holds the read end of that pipe
  (`readEnd_at_alloc`). The read end is the one `ledger_pipe2` installs: the slot `createdPipe`
  names cannot be an older one, since an older description of the pipe would make it a pipe of the
  source kernel (the main proof's `openPipeLive`), and the measured `pipe2` reply names its fresh pipe
  (`Sub.ChildExec.allocationFresh`). A resume of PID 1 keeps its table (`Pid1FdsFrame`), so `o` is a reply;
* from `o` to the pending fork every descriptor call PID 1 completes is a `pipe2`, which fills free
  slots, or a `close` of a descriptor holding no readable description of the pipe
  (`PrepCloseKeepsSink`), so the slot survives (`ledger_keep`);
* the fork edge keeps the active attempt and its output pipe (`Launch.StepEvo`), so the pipe is
  `p.output`.

Explicit hypotheses:
* `Pid1FdsFrame` (as for `pid1ReadsSink_of`);
* `PrepCloseKeepsSink` (PID-1 prep census between the output `pipe2` and the fork), which
  `prepCloseKeepsSink_of` (`PrepCloses.lean`) proves from `Pid1FdsFrame`, `LaunchStarting` and
  `OutputToClock`.

`Pid1ReadsAtFork` now also takes the validity of the monitor after the fork edge, which
`fork_anchor` supplies from the invariant at the end of the history; `Launch.StepEvo` needs it.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Extra.ChildTrack Sub.ChildExec.Pipes Sub.Pid1OpenSites ForkHistory

/-! ## The census -/

/-- The descriptor call the edge completes, if any, is a `pipe2` or a `close` of a descriptor
that holds no readable description of the pipe. -/
def PipeOrClose (e : Edge) (pipe : PipeId) : Prop :=
  ∀ nr args, fdReply e = some (nr, args) →
    nr = 293 ∨ (nr = 3 ∧ ∀ file, descriptorFile? e.before pid1 (args.arg1.setWidth 32).toNat = some file →
      ¬ (file.target = .pipe pipe ∧ file.Readable))

/-- The PID-1 prep census (beside `ParentCloseKeepsSink`): between the `pipe2` that
created the active attempt's output pipe and PID 1's pending fork, every descriptor call PID 1
completes is a `pipe2` or a `close` naming no readable description of the output pipe. Truth: after
the second `pipe2` (0x451088) the prepare code issues the third `pipe2` (0x451090) and the input
`close` at 0x403409 (`SESSION.pipes[1]`, the input pipe's write end; `PrepStage.inClosePending`
has it as `PendingPipeClose id0 fd0` on a writable description of pipe `id0`); from the clock
sample to the fork there are no calls (`clockDeadlineFromCaller_at_pendingFork`);
the panic path ends in `gate_stop` and reaches no fork.

`o` is the edge that recorded slot 1 of the active attempt (`Pid1Prov.PipeAllocationAt`), not any
edge whose `createdPipe` is `id`: pipe identities recycle (`KernelData.freshPipe` is the highest
live identity plus one), so an earlier attempt's `pipe2` can have recorded the same identity, and
that attempt's cleanup closes the readable end. Proved as `prepCloseKeepsSink_of`
(`PrepCloses.lean`). -/
def PrepCloseKeepsSink : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {call : KernelData.PendingSyscall s.external pid1}
    {pre mid tail : List Edge} {o e : Edge} {id : PipeId} {i : Nat} {q : Spec.Gate.Attempt},
    Invariant installed h s w → s.external.pendingSyscall? pid1 = some call →
    Engine.syscallNumber call.entry.context = 57 →
    h = pre ++ o :: (mid ++ e :: tail) → Pid1Prov.PipeAllocationAt pre o i 1 q id →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.pipes[1]? = some id → PipeOrClose e id

/-! ## One edge -/

/-- An edge whose descriptor call, if any, is a `pipe2` or a `close` of another descriptor keeps a
readable slot of the pipe in the ledger. -/
theorem ledgerReads_pipeStep {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} {pipe : PipeId}
    (inv : Invariant installed pre s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (agrees : Agrees (pid1FdLedger pre) s) (calls : PipeOrClose ⟨s, d, u, es⟩ pipe)
    (held : LedgerReads pre pipe) : LedgerReads (pre ++ [⟨s, d, u, es⟩]) pipe := by
  cases completed : fdReply ⟨s, d, u, es⟩ with
  | none =>
    unfold LedgerReads
    rw [pid1FdLedger_snoc_other completed]
    exact held
  | some c =>
    obtain ⟨nr, args⟩ := c
    rcases calls nr args completed with pipe2 | ⟨close, other⟩
    · cases d with
      | reply answers =>
        by_cases cur : s.external.current = some pid1
        · cases pend : s.external.pendingSyscall? pid1 with
          | none => simp [fdReply, cur, pend] at completed
          | some call =>
            by_cases mem : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293]
            · simp only [fdReply, cur, pend, Option.bind_some, ite_true, mem, Option.some.injEq,
                Prod.mk.injEq] at completed
              obtain ⟨hnr, _⟩ := completed
              have number : Engine.syscallNumber call.entry.context = 293 := by
                apply BitVec.eq_of_toNat_eq
                rw [hnr, pipe2]
                rfl
              obtain ⟨n, g, slot, target, readable⟩ := held
              obtain ⟨r, v, _, _, outcome⟩ := ledger_pipe2 inv mi step pend number agrees
              rcases outcome with ⟨_, kept⟩ |
                ⟨_, rd, wr, _, _, _, low, _, wrFree, _, _, _, _, _, _, _, kept⟩
              · obtain ⟨f, slot', target', readable'⟩ := slot_reads (kept n) slot target readable
                exact ⟨n, f, slot', target', readable'⟩
              · have neRd : n ≠ rd := fun same => by
                  rw [same, low.1] at slot
                  cases slot
                have neWr : n ≠ wr := fun same => by
                  rw [same, wrFree] at slot
                  cases slot
                obtain ⟨f, slot', target', readable'⟩ :=
                  slot_reads (kept n neRd neWr) slot target readable
                exact ⟨n, f, slot', target', readable'⟩
            · simp [fdReply, cur, pend] at completed
              exact (mem (by simpa using completed.1)).elim
        · simp [fdReply, cur] at completed
      | run _ => simp [fdReply] at completed
      | schedule _ => simp [fdReply] at completed
      | network _ _ => simp [fdReply] at completed
      | trigger _ _ => simp [fdReply] at completed
      | externalPipeEnd _ => simp [fdReply] at completed
      | reapExternal _ => simp [fdReply] at completed
      | resume _ _ => simp [fdReply] at completed
    · refine ledgerReads_step inv mi step agrees (fun nr' args' again => ?_) held
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (again.symm.trans completed))
      exact ⟨close, other⟩

/-- A stretch of the history whose descriptor calls are `pipe2`s and `close`s of other
descriptors keeps a readable slot of the pipe in the ledger. -/
theorem ledger_keep (frame : Pid1FdsFrame) {pipe : PipeId} :
    ∀ (seg : List Edge) {base post h : List Edge} {s : KernelState} {w : Cursor},
      Invariant installed h s w → h = base ++ seg ++ post →
      (∀ past e rest, seg = past ++ e :: rest → PipeOrClose e pipe) →
      LedgerReads base pipe → LedgerReads (base ++ seg) pipe
  | [], _, _, _, _, _, _, _, _, held => by simpa using held
  | e :: rest, base, post, h, s, w, inv, split, calls, held => by
    have whole : h = base ++ e :: (rest ++ post) := by simp [split]
    obtain ⟨v, cut⟩ := inv.prefix base.length e (by rw [whole]; simp)
    rw [whole, List.take_left] at cut
    have step := (CallSetup.last_segment (whole ▸ inv.reached)).1
    have agrees := ledgerAt cut cut.sourceFacts.prefixMachine frame
    have next := ledgerReads_pipeStep cut cut.sourceFacts.machine step agrees
      (calls [] e rest rfl) held
    have later := ledger_keep frame rest (base := base ++ [e]) (post := post) inv
      (by simp [split]) (fun past x more eq => calls (e :: past) x more (by simp [eq])) next
    simpa using later

/-! ## The output `pipe2` -/

/-- Copy (Contracts/Launch/ExecPipes.lean `held_of_created`, main proof): the pipe a completed PID-1
`pipe2` records is named by a descriptor of PID 1 after the edge. -/
theorem created_file {e : Edge} {c : Call} {id : PipeId} (who : c.tid = pid1)
    (created : createdPipe e c = some id) :
    ∃ n file, descriptorFile? e.after pid1 n = some file ∧ file.target = .pipe id := by
  unfold createdPipe at created
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at created
  obtain ⟨_, _, bytes, _, file, found, rest⟩ := created
  rw [who] at found
  refine ⟨_, file, found, ?_⟩
  cases target : file.target <;> simp [target] at rest
  rw [rest]

/-- The read end `pipe2` installs is readable, whatever the nonblocking bit. -/
theorem readEnd_readable {f : OpenFile} {x : BitVec 32}
    (status : f.status = OpenFlags.O_RDONLY ||| (x &&& OpenFlags.O_NONBLOCK)) : f.Readable := by
  have zero : OpenFlags.O_RDONLY = 0#32 := rfl
  have low : (OpenFlags.O_RDONLY ||| (x &&& OpenFlags.O_NONBLOCK)) &&& 3#32 = 0#32 := by
    rw [zero, BitVec.zero_or, BitVec.and_assoc,
      show (OpenFlags.O_NONBLOCK &&& 3#32) = 0#32 by decide, BitVec.and_zero]
  have path : (OpenFlags.O_RDONLY ||| (x &&& OpenFlags.O_NONBLOCK)) &&& OpenFlags.O_PATH = 0#32 := by
    rw [zero, BitVec.zero_or, BitVec.and_assoc,
      show (OpenFlags.O_NONBLOCK &&& OpenFlags.O_PATH) = 0#32 by decide, BitVec.and_zero]
  unfold OpenFile.Readable OpenFile.hasFlag
  rw [status, path]
  refine ⟨by decide, Or.inl ?_⟩
  have mod := congrArg BitVec.toNat low
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at mod
  exact mod

/-- The call a reply edge reports is the pending call of the current task. -/
theorem reply_pending {sb sa : KernelState} {a : List Answer} {ev : List Event} {c : Call}
    (call : (Edge.mk sb (.reply a) sa ev).call = some c) :
    ∃ caller : KernelData.PendingSyscall sb.external c.tid, sb.external.current = some c.tid ∧
      sb.external.pendingSyscall? c.tid = some caller ∧
      (Engine.syscallNumber caller.entry.context).toNat = c.nr := by
  unfold Edge.call at call
  simp only [Option.bind_eq_bind] at call
  cases cur : sb.external.current with
  | none => simp [cur] at call
  | some t =>
    simp only [cur, Option.bind_some] at call
    cases p : sb.external.pendingSyscall? t with
    | none => simp [p] at call
    | some caller =>
      simp only [p, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at call
      obtain ⟨_, _, rfl⟩ := call
      exact ⟨caller, rfl, p, rfl⟩

/-- After the edge that completed PID 1's `pipe2` recording the pipe `id`, the ledger holds a
readable description of `id`. -/
theorem readEnd_at_alloc (frame : Pid1FdsFrame) {pre : List Edge} {o : Edge} {w : Cursor}
    {c : Call} {id : PipeId} (inv : Invariant installed pre o.before w)
    (step : Engine.step P o.before o.decision = .next o.after o.events)
    (call : o.call = some c) (who : c.tid = pid1) (nr : c.nr = 293)
    (created : createdPipe o c = some id) : LedgerReads (pre ++ [o]) id := by
  have fresh : o.before.external.pipes.contains id = false :=
    Sub.ChildExec.allocationFresh inv inv.sourceFacts (MachineInv.step inv inv.sourceFacts.machine step)
      step call who nr created
  have notHeld : ∀ n f, descriptorFile? o.before pid1 n = some f → f.target = .pipe id → False := by
    intro n f held target
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨_, _, _, _, _, _, opened⟩ := held
    have live := openPipeLive inv opened target
    rw [fresh] at live
    cases live
  obtain ⟨n, file, found, target⟩ := created_file who created
  have mi : MachineInv o.before := inv.sourceFacts.machine
  have agrees := ledgerAt inv inv.sourceFacts.prefixMachine frame
  have stale : ∀ before, before = pid1FdLedger pre n → SlotKept before (some file) → False := by
    intro before eq kept
    cases hb : before with
    | none =>
      rw [hb] at kept
      exact kept
    | some g =>
      rw [hb] at kept
      obtain ⟨_, tk⟩ := kept
      rw [target] at tk
      obtain ⟨f, held, _, tk'⟩ := agrees.held n g (by rw [← eq, hb])
      rw [pipe_kept_back tk] at tk'
      exact notHeld n f held (pipe_kept tk')
  obtain ⟨sb, d, sa, ev⟩ := o
  rcases Contracts.Attempt.call_cases call with ⟨a, dec, cur⟩ | ⟨a, dec⟩
  · simp only at dec
    subst dec
    obtain ⟨ctid, cnr, cargs, cres⟩ := c
    simp only at who nr
    subst who
    obtain ⟨caller, _, pend, num0⟩ := reply_pending call
    have num : (Engine.syscallNumber caller.entry.context).toNat = 293 := num0.trans nr
    have number : Engine.syscallNumber caller.entry.context = 293 :=
      BitVec.eq_of_toNat_eq (by rw [num]; rfl)
    have after := (fdReply_run inv mi step pend (by rw [num]; decide)).1
    have slotAfter : pid1FdLedger (pre ++ [⟨sb, .reply a, sa, ev⟩]) n = some file := by
      rw [after]
      exact found
    obtain ⟨r, v, _, _, outcome⟩ := ledger_pipe2 inv mi step pend number agrees
    rcases outcome with ⟨_, kept⟩ |
      ⟨_, rd, wr, id', fr, fw, _, _, _, _, frAt, frT, frS, fwAt, fwT, _, kept⟩
    · have k := kept n
      rw [slotAfter] at k
      exact (stale _ rfl k).elim
    · have same : id' = id := by
        by_cases hrd : n = rd
        · subst hrd
          rw [slotAfter] at frAt
          obtain rfl := Option.some.inj frAt
          rw [frT] at target
          exact OpenTarget.pipe.inj target
        · by_cases hwr : n = wr
          · subst hwr
            rw [slotAfter] at fwAt
            obtain rfl := Option.some.inj fwAt
            rw [fwT] at target
            exact OpenTarget.pipe.inj target
          · have k := kept n hrd hwr
            rw [slotAfter] at k
            exact (stale _ rfl k).elim
      subst same
      exact ⟨rd, fr, frAt, frT, readEnd_readable frS⟩
  · simp only at dec
    subst dec
    have eq := frame inv mi step (Or.inr ⟨c.tid, a, rfl⟩) (fun answers _ hd => by cases hd)
    obtain ⟨_, facts⟩ := mi.procs
    obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
    obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
      KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
    obtain ⟨f, back, _, tk⟩ := Pid1FdsEqExcept.descriptor_back
      (Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) eq) initFound tableOf (n := n) (fun no => no) found
    rw [target] at tk
    exact (notHeld n f back (pipe_kept_back tk)).elim

/-! ## The fork edge -/

/-- The fork edge keeps the active attempt and its already-recorded pipe at any positive slot. -/
theorem pipe_across_fork {pre : List Edge} {fork : Edge} {w : Cursor} {i : Nat}
    {q q' : Spec.Gate.Attempt} {j : Nat} {out out' : PipeId} {index : Nat} (positive : 0 < index)
    (inv : Invariant installed pre fork.before w) (valid : (monAt installed (pre ++ [fork])).valid = true)
    (active : (monAt installed pre).active = some i) (rec : (monAt installed pre).attempts[i]? = some q)
    (slot : q.pipes[index]? = some out)
    (active' : (monAt installed (pre ++ [fork])).active = some j)
    (rec' : (monAt installed (pre ++ [fork])).attempts[j]? = some q') (slot' : q'.pipes[index]? = some out') :
    out' = out := by
  have evo := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.stepEvo_at) installed (pre ++ [fork]) valid
    (fun k lt => by
      have bound : k ≤ pre.length := by simp at lt; omega
      have quiet := Launch.send82Quiet_of_invariant inv k bound
      rwa [List.take_append_of_le_length bound])
    (k := pre.length) (e := fork) (by simp)
  have shape := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.monAt_take_succ) installed (pre ++ [fork]) (k := pre.length) (e := fork)
    (by simp)
  rw [List.take_left] at evo
  rw [show (pre ++ [fork]).take (pre.length + 1) = pre ++ [fork] from List.take_of_length_le (by simp),
    List.take_left] at shape
  rw [shape] at active' rec'
  rcases evo.active_new j active' with same | big
  · obtain rfl := Option.some.inj (same.symm.trans active)
    obtain ⟨q2, at2, _, _, _, _, _, _, _, _, pipes⟩ := evo.active_evo j q active rec
    obtain rfl := Option.some.inj (at2.symm.trans rec')
    have size : index < q.pipes.size := (Array.getElem?_eq_some_iff.mp slot).1
    rcases pipes with eq | ⟨_, _, _, _, _, _, _, _, eq⟩
    · rw [eq] at slot'
      exact Option.some.inj (slot'.symm.trans slot)
    · rw [eq, Array.getElem?_push, if_neg (by omega)] at slot'
      exact Option.some.inj (slot'.symm.trans slot)
  · have small := (evo.pushed j q' big rec').2.2.2
    have size : index < q'.pipes.size := (Array.getElem?_eq_some_iff.mp slot').1
    omega

/-- The fork edge keeps the active attempt and its output pipe. -/
theorem output_across_fork {pre : List Edge} {fork : Edge} {w : Cursor} {i : Nat}
    {q q' : Spec.Gate.Attempt} {j : Nat} {out out' : PipeId}
    (inv : Invariant installed pre fork.before w) (valid : (monAt installed (pre ++ [fork])).valid = true)
    (active : (monAt installed pre).active = some i) (rec : (monAt installed pre).attempts[i]? = some q)
    (slot : q.pipes[1]? = some out)
    (active' : (monAt installed (pre ++ [fork])).active = some j)
    (rec' : (monAt installed (pre ++ [fork])).attempts[j]? = some q') (slot' : q'.pipes[1]? = some out') :
    out' = out :=
  pipe_across_fork (by decide : 0 < 1) inv valid active rec slot active' rec' slot'

/-! ## The leaf -/

theorem pid1ReadsAtFork_of (frame : Pid1FdsFrame) (census : PrepCloseKeepsSink) :
    Pid1ReadsAtFork := by
  intro pre fork tid p w inv valid birth
  obtain ⟨call, pending, nr, _⟩ := birth.2.2.2.1
  obtain ⟨q', active', rec', _, _, out', _⟩ := birth.2.2.2.2.1
  obtain ⟨i, q, _, output, _, _, _, active, rec, _, second, _, _,
    preO, o, mid, st, tail, split, alloc, _⟩ :=
    Pid1Prov.orderedPipeAllocations_at_fork inv inv.sourceFacts pending nr
  have same := output_across_fork inv valid active rec second active' rec' out'
  obtain ⟨_, c, _, _, _, _, _, seen, who, nr293, created, _⟩ := alloc.record
  obtain ⟨v, cutO⟩ := inv.prefix preO.length o (by rw [split]; simp)
  rw [split, List.take_left] at cutO
  have stepO := (CallSetup.last_segment (split ▸ inv.reached)).1
  have anchor := readEnd_at_alloc frame cutO stepO seen who nr293 created
  have kept := ledger_keep frame (mid ++ st :: tail) (base := preO ++ [o]) (post := []) inv
    (by simp [split])
    (fun past e rest eq => census inv pending nr (by rw [split, eq]) alloc active rec second) anchor
  have whole : (preO ++ [o]) ++ (mid ++ st :: tail) = pre := by simp [split]
  rw [whole] at kept
  rw [same]
  exact reads_of_ledger (ledgerAt inv inv.sourceFacts.prefixMachine frame) kept

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
