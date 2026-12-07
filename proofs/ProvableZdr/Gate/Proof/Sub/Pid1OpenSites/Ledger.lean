import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! # PID 1's descriptor ledger

`pid1FdLedger h` is PID 1's descriptor table as its completed descriptor calls in the history
`h` leave it: the fold of `ledgerStep` over the edges of `h`. Only a reply that completes one of
PID 1's own `open` (2), `close` (3), `socket` (41) or `pipe2` (293) changes it.

`ledgerAt` is the reached-state induction: at every reached state PID 1's table agrees with the
ledger slot by slot, and has no reserved slot. Its step uses

* `Pid1FdsEq` for a run, a schedule and a network event (`TablesOpenEq.run`, `.schedule`,
  `pid1FdsEq_network`),
* the effects `pid1_open_execute`, `pid1_close_execute`, `pid1_socket_execute` and
  `pid1_pipe2_fds` with `TablesOpenEq.completeSyscall` for PID 1's own descriptor calls,

and one hypothesis that no lemma on the main proof supplies, `frame : Pid1FdsFrame`: a reply or a
resume that completes none of PID 1's descriptor calls keeps PID 1's table (`Pid1FdsEq` across
the edge). This is `KernelFrame.pid1Fds_frame`; `noPid1FdCompletion_of_fdReply` is
the bridge from the ledger's `fdReply e = none` to its premise. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply
open ForkHistory

/-! ## The ledger -/

/-- The descriptor call of PID 1 that a reply edge completes: its number and its arguments. -/
def fdReply (e : Edge) : Option (Nat × RawArguments) :=
  match e.decision with
  | .reply _ =>
    if e.before.external.current = some pid1 then
      (e.before.external.pendingSyscall? pid1).bind fun call =>
        if (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293] then
          some ((Engine.syscallNumber call.entry.context).toNat,
            Engine.syscallArguments call.entry.context)
        else none
    else none
  | _ => none

/-- One edge of the ledger: a completed descriptor call of PID 1 leaves the table it returns to,
and every other edge leaves the ledger as it was. -/
def ledgerStep (ledger : Nat → Option OpenFile) (e : Edge) : Nat → Option OpenFile :=
  if (fdReply e).isSome then fun n => descriptorFile? e.after pid1 n else ledger

/-- PID 1's descriptor table as its completed descriptor calls in `h` leave it. -/
def pid1FdLedger (h : List Edge) : Nat → Option OpenFile :=
  h.foldl ledgerStep fun _ => none

@[simp] theorem pid1FdLedger_nil : pid1FdLedger [] = fun _ => none := rfl

theorem pid1FdLedger_snoc (h : List Edge) (e : Edge) :
    pid1FdLedger (h ++ [e]) = ledgerStep (pid1FdLedger h) e := by
  simp [pid1FdLedger, List.foldl_append]

theorem pid1FdLedger_snoc_other {h : List Edge} {e : Edge} (other : fdReply e = none) :
    pid1FdLedger (h ++ [e]) = pid1FdLedger h := by
  rw [pid1FdLedger_snoc, ledgerStep, other]
  rfl

theorem pid1FdLedger_snoc_call {h : List Edge} {e : Edge} {c} (call : fdReply e = some c) :
    pid1FdLedger (h ++ [e]) = fun n => descriptorFile? e.after pid1 n := by
  rw [pid1FdLedger_snoc, ledgerStep, call]
  rfl

/-- A table agrees with a ledger: a slot the ledger holds is held on a description of the same
status and target, a slot the ledger has free is free, and no slot is reserved. -/
structure Agrees (ledger : Nat → Option OpenFile) (s : KernelState) : Prop where
  held : ∀ n g, ledger n = some g → ∃ f, descriptorFile? s pid1 n = some f ∧
    f.status = g.status ∧ TargetKept g.target f.target
  free : ∀ n, ledger n = none → Pid1SlotFree s n
  noReserved : Pid1NoReserved s

namespace Agrees

/-- A slot held in the state is held in the ledger. -/
theorem ledger_of_held {ledger s} (agrees : Agrees ledger s) {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    {n : Nat} {f : OpenFile} (now : descriptorFile? s pid1 n = some f) :
    ∃ g, ledger n = some g := by
  cases slot : ledger n with
  | some g => exact ⟨g, rfl⟩
  | none =>
    have empty := agrees.free n slot init tbl hinit htbl
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at now
    obtain ⟨t, ht, ft, hft, entry, hslot, _⟩ := now
    obtain rfl := Option.some.inj (hinit.symm.trans ht)
    obtain rfl := Option.some.inj (htbl.symm.trans hft)
    unfold FileTable.occupied at empty
    rw [hslot] at empty
    simp at empty

/-- An edge that keeps PID 1's table keeps the agreement. -/
theorem of_fdsEq {ledger} {s u : KernelState} (eq : Pid1FdsEq s.external u.external)
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (old : Agrees ledger s) : Agrees ledger u := by
  refine ⟨?_, fun n slot => (eq.slotFree_iff hinit htbl n).mpr (old.free n slot),
    Pid1NoReserved.of_fdsEq eq hinit htbl old.noReserved⟩
  intro n g slot
  obtain ⟨f, hf, hst, htg⟩ := old.held n g slot
  obtain ⟨f', hf', hst', htg'⟩ := eq.descriptor_forth hf
  exact ⟨f', hf', hst'.trans hst, htg.trans htg'⟩

/-- The table a descriptor call of PID 1 returns to agrees with its own snapshot: outside the
slots `S` the call changes, the table is the old one, and each changed slot is now either free
or held. -/
theorem snapshot {ledger} {s u : KernelState} {k : KernelData} {S : Nat → Prop}
    {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (old : Agrees ledger s)
    (exc : Pid1FdsEqExcept S s.external k)
    (changed : ∀ n, S n → Pid1SlotFree {s with external := k} n ∨
      (descriptorFile? {s with external := k} pid1 n).isSome = true)
    (noRes : Pid1NoReserved {s with external := k})
    (done : Pid1FdsEq k u.external) :
    Agrees (fun n => descriptorFile? u pid1 n) u := by
  obtain ⟨init', hinit', hft', _⟩ := exc.task init hinit
  obtain ⟨tbl', htbl', _, _⟩ := exc.table init tbl hinit htbl
  have htblK : k.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
  let mid : KernelState := {s with external := k}
  have doneMid : Pid1FdsEq mid.external u.external := done
  have excMid : Pid1FdsEqExcept S s.external mid.external := exc
  refine ⟨fun n g slot => ⟨g, slot, rfl, .refl _⟩, ?_,
    Pid1NoReserved.of_fdsEq doneMid hinit' htblK noRes⟩
  intro n empty
  have emptyMid : descriptorFile? mid pid1 n = none := by
    cases held : descriptorFile? mid pid1 n with
    | none => rfl
    | some f =>
      obtain ⟨f', hf', _, _⟩ := doneMid.descriptor_forth held
      rw [empty] at hf'
      cases hf'
  by_cases hS : S n
  · rcases changed n hS with open_ | held
    · exact (doneMid.slotFree_iff hinit' htblK n).mpr open_
    · rw [emptyMid] at held
      cases held
  · have emptyOld : descriptorFile? s pid1 n = none := by
      cases held : descriptorFile? s pid1 n with
      | none => rfl
      | some f =>
        obtain ⟨f', hf', _, _⟩ := excMid.descriptor_forth hS held
        rw [emptyMid] at hf'
        cases hf'
    have slot : ledger n = none := by
      cases slot : ledger n with
      | none => rfl
      | some g =>
        obtain ⟨f, hf, _, _⟩ := old.held n g slot
        rw [emptyOld] at hf
        cases hf
    exact (doneMid.slotFree_iff hinit' htblK n).mpr
      ((excMid.slotFree_iff hinit htbl hS).mpr (old.free n slot))

end Agrees

/-! ## The kernel frame of the other replies and resumes -/

/-- The decision completes none of PID 1's calls that change its descriptor table: `open` (2),
`close` (3), `socket` (41), `pipe2` (293), `dup` (32) and `dup2` (33). -/
def NoPid1FdCompletion (d : Decision) (s : KernelState) : Prop :=
  ∀ answers (call : KernelData.PendingSyscall s.external pid1), d = .reply answers →
    s.external.pendingSyscall? pid1 = some call →
    (Engine.syscallNumber call.entry.context).toNat ∉ [2, 3, 41, 293, 32, 33]

/-- The frame the ledger takes from `KernelFrame.pid1Fds_frame`: a reply or a
resume that completes none of PID 1's descriptor calls keeps PID 1's descriptor table. -/
def Pid1FdsFrame : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es →
    ((∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers) →
    NoPid1FdCompletion d s → Pid1FdsEq s.external u.external

/-- An edge the ledger skips completes none of PID 1's descriptor calls: not the four the ledger
follows, and PID 1 issues neither `dup` nor `dup2`. -/
theorem noPid1FdCompletion_of_fdReply {e : Edge} (mi : MachineInv e.before)
    (other : fdReply e = none) : NoPid1FdCompletion e.decision e.before := by
  intro answers call reply pending listed
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
  have allowed := regs.1.allowed
  simp [fdReply, reply, cur, pending] at other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed allowed
  omega

/-! ## One edge -/

/-- The agreement across one accepted edge. `frame` is the kernel frame of the replies and
resumes that complete none of PID 1's descriptor calls. -/
theorem agrees_step {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event}
    (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (frame : fdReply ⟨s, d, u, es⟩ = none →
      ((∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers) →
      Pid1FdsEq s.external u.external)
    (old : Agrees (pid1FdLedger pre) s) :
    Agrees (pid1FdLedger (pre ++ [⟨s, d, u, es⟩])) u := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
    KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
  cases completed : fdReply ⟨s, d, u, es⟩ with
  | none =>
    rw [pid1FdLedger_snoc_other completed]
    have eq : Pid1FdsEq s.external u.external := by
      cases d with
      | run inputs => exact (Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq
      | schedule tid =>
        exact (Pid1FdsEq.TablesOpenEq.schedule
          (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq
      | network id event => exact Pid1FdsEq.pid1FdsEq_network step
      | trigger id answers =>
        rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
        contradiction
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid =>
        rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
        contradiction
      | reply answers => exact frame completed (.inl ⟨answers, rfl⟩)
      | resume tid answers => exact frame completed (.inr ⟨tid, answers, rfl⟩)
    exact old.of_fdsEq eq initFound tableOf
  | some c =>
    rw [pid1FdLedger_snoc_call completed]
    cases d with
    | reply answers =>
      simp only [fdReply] at completed
      split at completed
      · rename_i cur
        obtain ⟨call, pending, listed⟩ := Option.bind_eq_some_iff.mp completed
        split at listed
        · rename_i member
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, current, branches⟩
          · rw [cur] at idle
            cases idle
          · obtain rfl : pid1 = t := Option.some.inj (cur.symm.trans current)
            rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
              ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
            · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
              obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi pending ran
              have fin : Pid1FdsEq r.kernel u.external :=
                (Pid1FdsEq.TablesOpenEq.completeSyscall handled.2.1 handled.2.2 done).toPid1FdsEq
              have noKvm := inv.endpoint.noKvm
              suffices shape : ∃ S : Nat → Prop, Pid1FdsEqExcept S s.external r.kernel ∧
                  (∀ n, S n → Pid1SlotFree {s with external := r.kernel} n ∨
                    (descriptorFile? {s with external := r.kernel} pid1 n).isSome = true) ∧
                  Pid1NoReserved {s with external := r.kernel} by
                obtain ⟨S, exc, changed, noRes⟩ := shape
                exact Agrees.snapshot initFound tableOf old exc changed noRes fin
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with nr | nr | nr | nr
              · have number : Engine.syscallNumber call.entry.context = 2 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, noRes, failed | ⟨fd, f, _, _, installed, exc⟩⟩ :=
                  pid1_open_execute cur noKvm old.noReserved ran
                · exact ⟨fun _ => False, .of_fdsEq failed.2.2, fun _ no => no.elim, noRes⟩
                · exact ⟨(· = fd), exc, fun n at_ => .inr (by rw [at_, installed]; rfl), noRes⟩
              · have number : Engine.syscallNumber call.entry.context = 3 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, _, _, noRes, ⟨_, same, _⟩ | ⟨_, freed, exc, _⟩⟩ :=
                  pid1_close_execute cur noKvm mi.sockets old.noReserved ran
                · exact ⟨fun _ => False, .of_fdsEq same, fun _ no => no.elim, noRes⟩
                · exact ⟨_, exc, fun n at_ => .inl (at_ ▸ freed), noRes⟩
              · have number : Engine.syscallNumber call.entry.context = 41 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, _, noRes, ⟨_, _, same⟩ | ⟨fd, id, status, _, _, installed, exc⟩⟩ :=
                  pid1_socket_execute cur noKvm old.noReserved ran
                · exact ⟨fun _ => False, .of_fdsEq same, fun _ no => no.elim, noRes⟩
                · exact ⟨(· = fd), exc, fun n at_ => .inr (by rw [at_, installed]; rfl), noRes⟩
              · have number : Engine.syscallNumber call.entry.context = 293 :=
                  BitVec.eq_of_toNat_eq nr
                rw [number] at ran
                obtain ⟨v, _, noRes, ⟨_, same⟩ | ⟨_, rd, wr, id, _, _, hrd, hwr, exc⟩⟩ :=
                  pid1_pipe2_fds cur noKvm old.noReserved ran
                · exact ⟨fun _ => False, .of_fdsEq same, fun _ no => no.elim, noRes⟩
                · refine ⟨_, exc, fun n at_ => .inr ?_, noRes⟩
                  rcases at_ with rfl | rfl
                  · rw [hrd]; rfl
                  · rw [hwr]; rfl
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
            · obtain rfl := Option.some.inj (f0.symm.trans found)
              rw [ph0] at phase
              cases phase
        · cases listed
      · cases completed
    | run _ | schedule _ | resume _ _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ =>
      simp [fdReply] at completed

/-! ## Boot -/

private theorem loader_table {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) :
    ∃ t ft, s.external.task? pid1 = some t ∧ s.external.fileTable? t.fileTable = some ft ∧
      ft.reserved = ∅ ∧ ∀ n, ft.descriptors.get? n = none := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  exact ⟨_, _, rfl, rfl, rfl, fun _ => rfl⟩

/-- The loader gives PID 1 an empty descriptor table. -/
theorem agrees_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    Agrees (pid1FdLedger []) s := by
  have table : ∃ t ft, s.external.task? pid1 = some t ∧
      s.external.fileTable? t.fileTable = some ft ∧
      ft.reserved = ∅ ∧ ∀ n, ft.descriptors.get? n = none := by
    unfold sBoot at loaded
    cases exe : readExecutable gateElf with
    | error err => simp [exe, Except.toOption] at loaded
    | ok image =>
      simp only [exe, Except.toOption] at loaded
      exact loader_table (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
        (choice := b.choice) (cfg := _) (boot := _) loaded ⟨rfl, rfl, rfl⟩
  obtain ⟨t0, ft0, ht0, hft0, res, «slots»⟩ := table
  refine ⟨fun n g slot => by simp at slot, ?_, ?_⟩
  · intro n _ t ft ht hft
    obtain rfl := Option.some.inj (ht0.symm.trans ht)
    obtain rfl := Option.some.inj (hft0.symm.trans hft)
    unfold FileTable.occupied
    simp only [«slots» n, Option.isSome_none]
  · intro t ft ht hft
    obtain rfl := Option.some.inj (ht0.symm.trans ht)
    obtain rfl := Option.some.inj (hft0.symm.trans hft)
    exact res

/-! ## The reached-state induction -/

/-- At every reached state PID 1's descriptor table agrees with its ledger. -/
theorem ledgerAt {h s w} (inv : Invariant installed h s w)
    (pmi : ∀ e ∈ h, MachineInv e.before) (frame : Pid1FdsFrame) :
    Agrees (pid1FdLedger h) s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded => exact agrees_boot loaded
  | @snoc pre s0 d s1 es _ step ih =>
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length ⟨s0, d, s1, es⟩ (by simp)
    have inv0 : Invariant installed pre s0 w0 := by simpa using inv0Raw
    have mi0 : MachineInv s0 := pmi ⟨s0, d, s1, es⟩ (by simp)
    have old := ih inv0 (fun x hx => pmi x (by simp [hx]))
    exact agrees_step inv0 mi0 step
      (fun completed kind => frame inv0 mi0 step kind
        (noPid1FdCompletion_of_fdReply (e := ⟨s0, d, s1, es⟩) mi0 completed)) old

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
