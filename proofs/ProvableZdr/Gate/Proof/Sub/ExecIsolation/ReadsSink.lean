import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeEvidence
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory

/-!
# PID 1 keeps a read end of the output pipe during setup (`Pid1ReadsSink`)

`pid1ReadsSink_of` proves `Sub.ChildExec.Pipes.Pid1ReadsSink` through PID 1's descriptor ledger
(`Sub.Pid1OpenSites.pid1FdLedger`): at every reached state PID 1's table agrees with the ledger
(`ledgerAt`), and the ledger moves only at a reply that completes one of PID 1's `open`, `close`,
`socket` or `pipe2` (`fdReply`). So it is enough that

* the ledger holds a readable description of the output pipe after the fork: PID 1 holds one at
  its pending fork (`Pid1ReadsAtFork`), and the fork reply completes no descriptor call;
* each descriptor call PID 1 completes while the child is outstanding and in setup is a `close` of
  a descriptor holding no readable description of the output pipe (`Pid1SetupCloses`), so the held
  slot survives it (`ledger_close`).

Open, as explicit hypotheses:
* `Pid1FdsFrame` (`KernelFrame.pid1Fds_frame`, the premise of `ledgerAt`);
* `Pid1ReadsAtFork` (PID-1 prep, next to `DescriptorsAtFork`);
* `Pid1SetupCloses` (PID-1 setup census: the post-fork numbers and the close sites'
  arguments, `Sub.Pid1OpenSites.CloseArgs`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ChildExec.Pipes Sub.Pid1OpenSites ForkHistory

/-! ## The ledger holds a readable description of a pipe -/

/-- PID 1's ledger holds a readable description of the pipe. -/
def LedgerReads (h : List Edge) (pipe : PipeId) : Prop :=
  ∃ n g, pid1FdLedger h n = some g ∧ g.target = .pipe pipe ∧ g.Readable

theorem readable_congr {f g : OpenFile} (status : f.status = g.status) (readable : g.Readable) :
    f.Readable := by
  unfold OpenFile.Readable OpenFile.hasFlag at *
  rw [status]
  exact readable

theorem pipe_kept {a : OpenTarget} {pipe : PipeId} (kept : TargetKept (.pipe pipe) a) :
    a = .pipe pipe := by
  rcases kept with same | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · exact same
  all_goals cases bad

theorem pipe_kept_back {a : OpenTarget} {pipe : PipeId} (kept : TargetKept a (.pipe pipe)) :
    a = .pipe pipe := by
  rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm
  all_goals cases bad

/-- The table agreeing with the ledger holds what the ledger holds. -/
theorem reads_of_ledger {h : List Edge} {s : KernelState} {pipe : PipeId}
    (agrees : Agrees (pid1FdLedger h) s) (held : LedgerReads h pipe) : Pid1Reads s pipe := by
  obtain ⟨n, g, slot, target, readable⟩ := held
  obtain ⟨f, found, status, kept⟩ := agrees.held n g slot
  rw [target] at kept
  exact ⟨n, f, found, pipe_kept kept, readable_congr status readable⟩

/-- The ledger holds what the table agreeing with it holds. -/
theorem ledger_of_reads {h : List Edge} {s : KernelState} {pipe : PipeId}
    (agrees : Agrees (pid1FdLedger h) s) (reads : Pid1Reads s pipe) : LedgerReads h pipe := by
  obtain ⟨n, f, found, target, readable⟩ := reads
  have lookup := found
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at lookup
  obtain ⟨init, hinit, tbl, htbl, _, _, _⟩ := lookup
  obtain ⟨g, slot⟩ := agrees.ledger_of_held hinit htbl found
  obtain ⟨f', found', status, kept⟩ := agrees.held n g slot
  rw [found] at found'
  obtain rfl := Option.some.inj found'
  rw [target] at kept
  exact ⟨n, g, slot, pipe_kept_back kept, readable_congr status.symm readable⟩

theorem slot_reads {before after : Option OpenFile} {g : OpenFile} {pipe : PipeId}
    (kept : SlotKept before after) (slot : before = some g) (target : g.target = .pipe pipe)
    (readable : g.Readable) : ∃ f, after = some f ∧ f.target = .pipe pipe ∧ f.Readable := by
  subst slot
  cases after with
  | none => exact (show False from kept).elim
  | some f =>
    have pair : f.status = g.status ∧ TargetKept g.target f.target := kept
    obtain ⟨status, tk⟩ := pair
    rw [target] at tk
    exact ⟨f, rfl, pipe_kept tk, readable_congr status readable⟩

/-! ## One edge -/

/-- A descriptor call of PID 1 that the edge completes is a `close`, of a descriptor that holds no
readable description of the pipe. -/
def CloseOfOther (e : Edge) (pipe : PipeId) : Prop :=
  ∀ nr args, fdReply e = some (nr, args) →
    nr = 3 ∧ ∀ file, descriptorFile? e.before pid1 (args.arg1.setWidth 32).toNat = some file →
      ¬ (file.target = .pipe pipe ∧ file.Readable)

/-- An edge whose descriptor call, if any, is a `close` of another descriptor keeps a readable
slot of the pipe in the ledger. -/
theorem ledgerReads_step {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} {pipe : PipeId}
    (inv : Invariant installed pre s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (agrees : Agrees (pid1FdLedger pre) s) (calls : CloseOfOther ⟨s, d, u, es⟩ pipe)
    (held : LedgerReads pre pipe) : LedgerReads (pre ++ [⟨s, d, u, es⟩]) pipe := by
  cases completed : fdReply ⟨s, d, u, es⟩ with
  | none =>
    unfold LedgerReads
    rw [pid1FdLedger_snoc_other completed]
    exact held
  | some c =>
    obtain ⟨nr, args⟩ := c
    obtain ⟨close, other⟩ := calls nr args completed
    cases d with
    | reply answers =>
      by_cases cur : s.external.current = some pid1
      · cases pend : s.external.pendingSyscall? pid1 with
        | none => simp [fdReply, cur, pend] at completed
        | some call =>
          by_cases mem : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293]
          · simp only [fdReply, cur, pend, Option.bind_some, ite_true, mem, Option.some.injEq,
              Prod.mk.injEq] at completed
            obtain ⟨hnr, hargs⟩ := completed
            have number : Engine.syscallNumber call.entry.context = 3 := by
              apply BitVec.eq_of_toNat_eq
              rw [hnr, close]
              rfl
            obtain ⟨n, g, slot, target, readable⟩ := held
            obtain ⟨r, v, _, _, outcome⟩ := ledger_close inv mi step pend number agrees
            rcases outcome with ⟨_, _, kept⟩ | ⟨_, _, _, kept⟩
            · obtain ⟨f, slot', target', readable'⟩ := slot_reads (kept n) slot target readable
              exact ⟨n, f, slot', target', readable'⟩
            · have ne : n ≠
                  ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat := by
                intro same
                obtain ⟨f, found, status, tk⟩ := agrees.held n g slot
                rw [target] at tk
                rw [same, hargs] at found
                exact other f found ⟨pipe_kept tk, readable_congr status readable⟩
              obtain ⟨f, slot', target', readable'⟩ := slot_reads (kept n ne) slot target readable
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

/-! ## The open facts -/

/-- OPEN (PID-1 prep): at PID 1's pending fork of an attempt, PID 1 holds a readable description of
the attempt's output pipe. Truth: the read end of the second `pipe2` (slot 4, the word
`SESSION.pipes[2]` at `0x451088`), which no prepare call closes; it sits next to slots 2, 5 and 7
of `DescriptorsAtFork` (the `parentFork` case of the main proof's `Extra.childTrack_step`). -/
def Pid1ReadsAtFork : Prop :=
  ∀ {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels} {w : Cursor},
    Invariant installed pre fork.before w → (monAt installed (pre ++ [fork])).valid = true →
    Birth pre fork tid p → Pid1Reads fork.before p.output

/-! ## Along the setup walk -/

theorem fork_not_fd {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels}
    (birth : Birth pre fork tid p) : fdReply fork = none := by
  obtain ⟨call, pend, nr, _⟩ := birth.2.2.2.1
  unfold fdReply
  split
  · split
    · rw [pend, Option.bind_some, nr]
      rfl
    · rfl
  · rfl

/-- The tail's invariants at each cut, from the invariant at its end. -/
theorem at_cuts {h : List Edge} {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge}
    {tail : List Edge} (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail) :
    ∀ past e rest, tail = past ++ e :: rest →
      ∃ w, Invariant installed ((pre ++ [fork]) ++ past) e.before w := by
  intro past e rest at_
  have full : h = ((pre ++ [fork]) ++ past) ++ e :: rest := by
    simp [split, at_, List.append_assoc]
  obtain ⟨v, cut⟩ := inv.prefix ((pre ++ [fork]) ++ past).length e (by rw [full]; simp)
  rw [full, List.take_left] at cut
  exact ⟨v, cut⟩

/-- The ledger holds a readable description of the output pipe after the fork. -/
theorem fork_anchor (frame : Pid1FdsFrame) (base : Pid1ReadsAtFork) {h : List Edge}
    {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge} {tail : List Edge} {tid : Tid}
    {p : AttemptChannels} (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail)
    (birth : Birth pre fork tid p) : LedgerReads (pre ++ [fork]) p.output := by
  obtain ⟨v, invFork⟩ : ∃ v, Invariant installed pre fork.before v := by
    obtain ⟨v, cut⟩ := inv.prefix pre.length fork (by rw [split]; simp)
    rw [split, List.take_left] at cut
    exact ⟨v, cut⟩
  have valid : (monAt installed (pre ++ [fork])).valid = true := by
    have whole := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.monAt_valid_take) inv.endpoint.monitor (pre.length + 1)
    rwa [split, show pre ++ fork :: tail = (pre ++ [fork]) ++ tail by simp,
      List.take_left' (by simp)] at whole
  have atFork := ledger_of_reads (ledgerAt invFork invFork.sourceFacts.prefixMachine frame)
    (base invFork valid birth)
  unfold LedgerReads
  rw [pid1FdLedger_snoc_other (fork_not_fd birth)]
  exact atFork

/-! ## The leaf -/

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
