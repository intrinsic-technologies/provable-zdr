import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Proof.Pid1Prov.SavedSource
import ProvableZdr.Gate.Proof.Machine.ChildOpen

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.Pid1OpenSites ForkHistory

/-- Every NSM description in the ledger can be used for ordinary device operations. -/
def NsmOrdinary (L : Nat → Option OpenFile) : Prop :=
  ∀ n f, L n = some f → f.target = .driver (.nsm 2) → f.hasFlag Files.OpenFlags.O_PATH = false

private theorem nsm_before {a b : OpenTarget} (kept : TargetKept a b)
    (later : b = .driver (.nsm 2)) : a = .driver (.nsm 2) := by
  subst b
  rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm
  all_goals cases bad

private theorem table_ordinary_of_back {s u : KernelState} (bk : Pid1SlotsBack s.external u.external)
    (old : NsmOrdinary (descriptorFile? s pid1)) : NsmOrdinary (descriptorFile? u pid1) := by
  intro n f live nsm
  obtain ⟨g, slot, status, kept⟩ := bk.held live
  simpa only [OpenFile.hasFlag, status] using old n g slot (nsm_before kept nsm)

private theorem table_ordinary_of_agrees {s : KernelState} {L} (agree : Agrees L s)
    (old : NsmOrdinary L) {t table} (task : s.external.task? pid1 = some t)
    (ft : s.external.fileTable? t.fileTable = some table) : NsmOrdinary (descriptorFile? s pid1) := by
  intro n f live nsm
  obtain ⟨g, slot⟩ := agree.ledger_of_held task ft live
  obtain ⟨f', lookup, status, kept⟩ := agree.held n g slot
  obtain rfl := Option.some.inj (lookup.symm.trans live)
  simpa only [OpenFile.hasFlag, status] using old n g slot (nsm_before kept nsm)

private theorem open_flag (req : Files.Open.Request) (ordinary : req.pathOnly = false)
    (target : OpenTarget) :
    (OpenFile.mk target 0 (Files.Open.openStatus req.flags)).hasFlag Files.OpenFlags.O_PATH = false := by
  unfold Files.Open.Request.pathOnly at ordinary
  simp only [OpenFile.hasFlag, Files.Open.openStatus, BitVec.and_assoc]
  exact ordinary

private theorem open_ordinary {s : KernelState} {raw answers cpu r}
    (cur : s.external.current = some pid1)
    (ordinary : (Files.Open.Arguments.decode raw).toRequest.pathOnly = false)
    (old : NsmOrdinary (descriptorFile? s pid1))
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    NsmOrdinary (descriptorFile? {s with external := r.kernel} pid1) := by
  let F (k : KernelData) := NsmOrdinary (descriptorFile? {s with external := k} pid1)
  refine (Walk.dispatch_keeps (Φ := F) (post := fun _ => True)
    (handler := Handler.returning fun a => growingStacks (Files.Open.execute (Files.Open.Arguments.decode a)))
    rfl (fun _ _ act h => table_ordinary_of_back (s := {s with external := _})
      (u := {s with external := _}) (.of_replied act.replied) h) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  refine ⟨growing_result (P := fun k => k.current = some pid1 ∧ F k) (Q := fun _ k => F k)
    (fun k sp start count perm kind before => ?_) (fun {ctx last v} before direct => ?_)
    ⟨cur, old⟩ inner, trivial⟩
  · have q := Quiet.grow k sp start count perm kind
    exact ⟨q.current.trans before.1, table_ordinary_of_back (s := {s with external := k})
      (u := {s with external := _}) (.of_kept q.kept) before.2⟩
  · obtain ⟨rs, choice, ⟨_, read⟩, actual, _⟩ := Files.open_run_effect direct
    obtain ⟨_, t, current, _, idEq, _, tableAt, _⟩ := Files.open_resources_of_ok read
    have task : ctx.kernel.task? pid1 = some t := by
      simpa [KernelData.currentTask?, before.1] using current
    have table : ctx.kernel.fileTable? t.fileTable = some rs.fileTable := by
      simpa [KernelData.currentFileTable?, current] using tableAt
    rw [actual]
    rcases Opens.effect_shape choice with q | ⟨mid, fd, target, q, effect⟩
    · exact table_ordinary_of_back (s := {s with external := ctx.kernel}) (u := {s with external := _})
        (.of_kept q.kept) before.2
    · have prior := table_ordinary_of_back (s := {s with external := ctx.kernel})
        (u := {s with external := mid}) (.of_kept q.kept) before.2
      have mt : mid.task? pid1 = some t := by simpa only [KernelData.task?, q.tasks] using task
      have mf : mid.fileTable? t.fileTable = some rs.fileTable := by
        simpa only [KernelData.fileTable?, q.tables] using table
      rw [effect, idEq]
      intro n f live nsm
      rw [descriptorFile?_installed s mid mt mf fd _ _ n] at live
      split at live
      · cases live
        exact open_flag _ ordinary target
      · exact prior n f live nsm

private theorem open_ledger {h s w u es answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (agree : Agrees (pid1FdLedger h) s)
    (old : NsmOrdinary (pid1FdLedger h))
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 2) :
    NsmOrdinary (pid1FdLedger (h ++ [⟨s, .reply answers, u, es⟩])) := by
  obtain ⟨next, cur, t, tbl, hit, ft, r, ran, fin⟩ :=
    fdReply_run inv src.machine step pending (by rw [nr]; decide)
  rw [nr] at ran
  have ordinary := (Pid1Prov.pendingOpenFlagsAndPage_of_table inv src.machine
    src.extra.transfers src.prefixMachine call nr).2
  have after := open_ordinary cur ordinary (table_ordinary_of_agrees agree old hit ft) ran
  have resource : ∃ b table, r.kernel.task? pid1 = some b ∧ r.kernel.fileTable? b.fileTable = some table := by
    obtain ⟨_, _, _, failed | ⟨_, _, _, _, _, updated⟩⟩ :=
      pid1_open_execute cur inv.endpoint.noKvm agree.noReserved ran
    · obtain ⟨b, atB, idEq, _⟩ := failed.2.2.task t hit
      obtain ⟨table, atTable, _, _⟩ := failed.2.2.table t tbl hit ft
      exact ⟨b, table, atB, idEq.symm ▸ atTable⟩
    · obtain ⟨b, atB, idEq, _⟩ := updated.task t hit
      obtain ⟨table, atTable, _, _⟩ := updated.table t tbl hit ft
      exact ⟨b, table, atB, idEq.symm ▸ atTable⟩
  obtain ⟨b, table, atB, atTable⟩ := resource
  rw [next]
  intro n f live nsm
  obtain ⟨g, was, same, kept⟩ :=
    fin.descriptor_back (s := {s with external := r.kernel}) atB atTable live
  simpa only [OpenFile.hasFlag, same] using after n g was (nsm_before kept nsm)

private theorem kept_slot {L : Nat → Option OpenFile} {slot n f} (old : NsmOrdinary L)
    (kept : SlotKept (L n) slot) (live : slot = some f) (nsm : f.target = .driver (.nsm 2)) :
    f.hasFlag Files.OpenFlags.O_PATH = false := by
  subst slot
  cases was : L n with
  | none => simp [SlotKept, was] at kept
  | some g =>
    obtain ⟨same, target⟩ : f.status = g.status ∧ TargetKept g.target f.target := by
      simpa only [SlotKept, was] using kept
    simpa only [OpenFile.hasFlag, same] using old n g was (nsm_before target nsm)

private theorem ledger_reply {h s w u es answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (agree : Agrees (pid1FdLedger h) s)
    (old : NsmOrdinary (pid1FdLedger h)) (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293]) :
    NsmOrdinary (pid1FdLedger (h ++ [⟨s, .reply answers, u, es⟩])) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with two | three | socket | pipe
  · exact open_ledger inv src agree old step pending (BitVec.toNat_inj.mp two)
  · obtain ⟨_, _, _, _, failed | ⟨_, _, empty, rest⟩⟩ :=
      ledger_close inv src.machine step pending (BitVec.toNat_inj.mp three) agree
    · exact fun n f live target => kept_slot old (failed.2.2 n) live target
    · intro n f live target
      by_cases same : n = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      · subst n; rw [empty] at live; contradiction
      · exact kept_slot old (rest _ same) live target
  · obtain ⟨_, _, _, _, failed | ⟨fd, g, id, _, _, newSlot, sock, rest⟩⟩ :=
      ledger_socket inv src.machine step pending (BitVec.toNat_inj.mp socket) agree
    · exact fun n f live target => kept_slot old (failed.2 n) live target
    · intro n f live target
      by_cases same : n = fd
      · subst n; obtain rfl := Option.some.inj (live.symm.trans newSlot)
        cases sock.symm.trans target
      · exact kept_slot old (rest _ same) live target
  · obtain ⟨_, _, _, _, failed | ⟨_, rd, wr, id, fr, fw, _, _, _, _, readAt,
      readTarget, _, writeAt, writeTarget, _, rest⟩⟩ :=
      ledger_pipe2 inv src.machine step pending (BitVec.toNat_inj.mp pipe) agree
    · exact fun n f live target => kept_slot old (failed.2 n) live target
    · intro n f live target
      by_cases readSlot : n = rd
      · subst n; obtain rfl := Option.some.inj (live.symm.trans readAt)
        cases readTarget.symm.trans target
      by_cases writeSlot : n = wr
      · subst n; obtain rfl := Option.some.inj (live.symm.trans writeAt)
        cases writeTarget.symm.trans target
      exact kept_slot old (rest _ readSlot writeSlot) live target

/-- Independently of the instruction being executed, any NSM slot in the reached
ledger has O_PATH clear. Only a measured ordinary open can establish such a slot. -/
theorem nsmOrdinary_ledger (frame : Pid1FdsFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : NsmOrdinary (pid1FdLedger h) := by
  apply SourceFacts.carried (X := fun h _ => NsmOrdinary (pid1FdLedger h)) _ _ inv src
  · intro b s _ _ n f live
    cases live
  · intro pre state v decision after events before facts old step
    let e : Edge := ⟨state, decision, after, events⟩
    cases tagged : fdReply e with
    | none => rwa [pid1FdLedger_snoc_other (e := e) tagged]
    | some tag =>
      cases decision <;> simp only [e, fdReply] at tagged <;> try contradiction
      case reply answers =>
        split at tagged
        · obtain ⟨call, pending, result⟩ := Option.bind_eq_some_iff.mp tagged
          split at result
          · exact ledger_reply before facts (Sub.Pid1FdSources.agreesAt frame before facts)
              old step pending (by assumption)
          · contradiction
        · contradiction

end ProvableZdr.Gate.Proof.Pid1Cases
