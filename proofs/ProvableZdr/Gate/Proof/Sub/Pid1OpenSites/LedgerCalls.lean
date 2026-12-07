import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger

/-! # How PID 1's descriptor calls move its ledger

One theorem for each of PID 1's descriptor calls: `ledger_open` (2), `ledger_close` (3),
`ledger_socket` (41) and `ledger_pipe2` (293). Each relates the ledger before the reply edge to
the ledger after it, through the value the handler returns:

* a failed call keeps every slot;
* `open` and `socket` fill the lowest free slot, whose number they return;
* `close` frees the slot its first argument names;
* `pipe2` fills the lowest free slot with the read end and the next lowest with the write end.

These are the steps from which the ledger at a call site follows from the sequence of PID 1's
descriptor calls in the history. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Contracts.Reply
open ForkHistory

/-- A slot holds the same thing in two ledgers: free in both, or held in both on descriptions of
the same status and target. -/
def SlotKept (before after : Option OpenFile) : Prop :=
  match before, after with
  | none, none => True
  | some g, some f => f.status = g.status ∧ TargetKept g.target f.target
  | _, _ => False

/-- `fd` is the lowest free slot of the ledger. -/
def LowestFree (ledger : Nat → Option OpenFile) (fd : Nat) : Prop :=
  ledger fd = none ∧ ∀ c < fd, (ledger c).isSome = true

/-! ## The ledger against the table -/

theorem free_descriptor_none {s : KernelState} {n : Nat} (free : Pid1SlotFree s n) :
    descriptorFile? s pid1 n = none := by
  cases held : descriptorFile? s pid1 n with
  | none => rfl
  | some f =>
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨t, ht, ft, hft, entry, hslot, _⟩ := held
    have empty := free t ft ht hft
    unfold FileTable.occupied at empty
    rw [hslot] at empty
    simp at empty

namespace Agrees

variable {ledger : Nat → Option OpenFile} {s : KernelState} {init : Task} {tbl : FileTable}

/-- A slot is free in the ledger exactly when PID 1's table has it unoccupied. -/
theorem none_iff (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (old : Agrees ledger s) (n : Nat) :
    ledger n = none ↔ tbl.occupied n = false := by
  constructor
  · exact fun slot => old.free n slot init tbl hinit htbl
  · intro empty
    cases slot : ledger n with
    | none => rfl
    | some g =>
      obtain ⟨f, hf, _, _⟩ := old.held n g slot
      rw [free_descriptor_none (fun t ft ht hft => by
        obtain rfl := Option.some.inj (hinit.symm.trans ht)
        obtain rfl := Option.some.inj (htbl.symm.trans hft)
        exact empty)] at hf
      cases hf

theorem some_iff (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (old : Agrees ledger s) (n : Nat) :
    (ledger n).isSome = true ↔ tbl.occupied n = true := by
  have key := old.none_iff hinit htbl n
  cases slot : ledger n <;> cases occ : tbl.occupied n <;> simp_all

theorem lowestFree (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (old : Agrees ledger s) {fd : Nat}
    (low : tbl.occupied fd = false ∧ ∀ c < fd, tbl.occupied c = true) : LowestFree ledger fd :=
  ⟨(old.none_iff hinit htbl fd).mpr low.1, fun c lt => (old.some_iff hinit htbl c).mpr (low.2 c lt)⟩

/-- Outside the slots a call changes, the table it returns to holds what the ledger held. -/
theorem kept {S : Nat → Prop} {u : KernelState} (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) (old : Agrees ledger s)
    (exc : Pid1FdsEqExcept S s.external u.external) {n : Nat} (hS : ¬S n) :
    SlotKept (ledger n) (descriptorFile? u pid1 n) := by
  cases slot : ledger n with
  | none =>
    rw [free_descriptor_none ((exc.slotFree_iff hinit htbl hS).mpr (old.free n slot))]
    exact True.intro
  | some g =>
    obtain ⟨f, hf, hst, htg⟩ := old.held n g slot
    obtain ⟨f', hf', hst', htg'⟩ := exc.descriptor_forth hS hf
    rw [hf']
    exact (show f'.status = g.status ∧ TargetKept g.target f'.target from
      ⟨hst'.trans hst, htg.trans htg'⟩)

end Agrees

/-! ## A reply to one of PID 1's descriptor calls -/

/-- The reply edge of a pending descriptor call of PID 1: the ledger takes the table the edge
ends in, and that table is the one the handler returns. -/
theorem fdReply_run {pre : List Edge} {s : KernelState} {w : Cursor} {answers u es}
    (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293]) :
    pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) = (fun n => descriptorFile? u pid1 n) ∧
    s.external.current = some pid1 ∧
    ∃ init tbl, s.external.task? pid1 = some init ∧
      s.external.fileTable? init.fileTable = some tbl ∧
    ∃ r, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      Pid1FdsEq r.kernel u.external := by
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
    KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
  have completed : fdReply ⟨s, .reply answers, u, es⟩ =
      some ((Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context) := by
    simp only [fdReply, cur, ite_true, pending, Option.bind_some, member]
  refine ⟨pid1FdLedger_snoc_call completed, cur, init, tbl, initFound, tableOf, ?_⟩
  rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, current, branches⟩
  · rw [cur] at idle
    cases idle
  · obtain rfl : pid1 = t := Option.some.inj (cur.symm.trans current)
    rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
      ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
    · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
      obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi pending ran
      exact ⟨r, ran,
        (Pid1FdsEq.TablesOpenEq.completeSyscall handled.2.1 handled.2.2 done).toPid1FdsEq⟩
    · obtain rfl := Option.some.inj (f0.symm.trans found)
      rw [ph0] at phase
      cases phase
    · obtain rfl := Option.some.inj (f0.symm.trans found)
      rw [ph0] at phase
      cases phase
    · obtain rfl := Option.some.inj (f0.symm.trans found)
      rw [ph0] at phase
      cases phase

variable {pre : List Edge} {s : KernelState} {w : Cursor} {answers : List Answer}
  {u : KernelState} {es : List Event}

/-- `open`: a failure keeps every slot, and a success fills the lowest free slot and returns its
number. -/
theorem ledger_open (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 2)
    (old : Agrees (pid1FdLedger pre) s) :
    ∃ r v, Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      ((v.msb = true ∧ ∀ n, SlotKept (pid1FdLedger pre n)
          (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) ∨
       ∃ fd f, v = BitVec.ofNat 64 fd ∧ LowestFree (pid1FdLedger pre) fd ∧
         pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) fd = some f ∧
         ∀ n, n ≠ fd → SlotKept (pid1FdLedger pre n)
           (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) := by
  obtain ⟨next, cur, init, tbl, hinit, htbl, r, ran, fin⟩ :=
    fdReply_run inv mi step pending (by rw [number]; decide)
  rw [number] at ran
  rw [next]
  obtain ⟨v, out, _, failed | ⟨fd, f, value, low, installed, exc⟩⟩ :=
    pid1_open_execute cur inv.endpoint.noKvm old.noReserved ran
  · refine ⟨r, v, ran, out, .inl ⟨failed.1, fun n => ?_⟩⟩
    exact old.kept hinit htbl
      ((Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) failed.2.2).trans_fdsEq fin) (fun no => no)
  · obtain ⟨f', hf', _, _⟩ :=
      fin.descriptor_forth (s := {s with external := r.kernel}) installed
    exact ⟨r, v, ran, out, .inr ⟨fd, f', value, old.lowestFree hinit htbl (low init tbl hinit htbl),
      hf', fun n ne => old.kept hinit htbl (exc.trans_fdsEq fin) ne⟩⟩

/-- `socket`: a failure keeps every slot, and a success fills the lowest free slot with a socket
and returns its number. -/
theorem ledger_socket (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 41)
    (old : Agrees (pid1FdLedger pre) s) :
    ∃ r v, Syscalls.execute s.external 41 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      ((v.msb = true ∧ ∀ n, SlotKept (pid1FdLedger pre n)
          (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) ∨
       ∃ fd f id, v = BitVec.ofNat 64 fd ∧ LowestFree (pid1FdLedger pre) fd ∧
         pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) fd = some f ∧
         f.target = .socket id ∧
         ∀ n, n ≠ fd → SlotKept (pid1FdLedger pre n)
           (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) := by
  obtain ⟨next, cur, init, tbl, hinit, htbl, r, ran, fin⟩ :=
    fdReply_run inv mi step pending (by rw [number]; decide)
  rw [number] at ran
  rw [next]
  obtain ⟨v, out, _, _, failed | ⟨fd, id, status, value, low, installed, exc⟩⟩ :=
    pid1_socket_execute cur inv.endpoint.noKvm old.noReserved ran
  · refine ⟨r, v, ran, out, .inl ⟨failed.1, fun n => ?_⟩⟩
    exact old.kept hinit htbl
      ((Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) failed.2.2).trans_fdsEq fin) (fun no => no)
  · obtain ⟨f', hf', _, htg⟩ :=
      fin.descriptor_forth (s := {s with external := r.kernel}) installed
    exact ⟨r, v, ran, out, .inr ⟨fd, f', id, value,
      old.lowestFree hinit htbl (low init tbl hinit htbl), hf', htg.eq ⟨nofun, nofun, nofun⟩,
      fun n ne => old.kept hinit htbl (exc.trans_fdsEq fin) ne⟩⟩

/-- `close`: `EBADF` on a free slot keeps every slot, and a success frees the held slot the
first argument names. -/
theorem ledger_close (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 3)
    (old : Agrees (pid1FdLedger pre) s) :
    ∃ r v, Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      ((v = Errno.EBADF.result ∧
          pid1FdLedger pre ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
            none ∧
          ∀ n, SlotKept (pid1FdLedger pre n)
            (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) ∨
       (v = 0 ∧
          (pid1FdLedger pre
            ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat).isSome = true ∧
          pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩])
            ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = none ∧
          ∀ n, n ≠ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat →
            SlotKept (pid1FdLedger pre n)
              (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n))) := by
  obtain ⟨next, cur, init, tbl, hinit, htbl, r, ran, fin⟩ :=
    fdReply_run inv mi step pending (by rw [number]; decide)
  rw [number] at ran
  rw [next]
  obtain ⟨v, out, _, _, _, ⟨value, same, absent⟩ | ⟨value, freed, exc, f, present⟩⟩ :=
    pid1_close_execute cur inv.endpoint.noKvm mi.sockets old.noReserved ran
  · refine ⟨r, v, ran, out, .inl ⟨value, ?_, fun n => ?_⟩⟩
    · cases slot : pid1FdLedger pre
          ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat with
      | none => rfl
      | some g =>
        obtain ⟨f, hf, _, _⟩ := old.held _ g slot
        rw [absent] at hf
        cases hf
    · exact old.kept hinit htbl
        ((Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) same).trans_fdsEq fin) (fun no => no)
  · obtain ⟨init', hinit', hft', _⟩ := exc.task init hinit
    obtain ⟨tbl', htbl', _, _⟩ := exc.table init tbl hinit htbl
    have htblK : r.kernel.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
    obtain ⟨g, slot⟩ := old.ledger_of_held hinit htbl present
    refine ⟨r, v, ran, out, .inr ⟨value, by rw [slot]; rfl, ?_,
      fun n ne => old.kept hinit htbl (exc.trans_fdsEq fin) ne⟩⟩
    exact free_descriptor_none
      ((fin.slotFree_iff (s := {s with external := r.kernel}) hinit' htblK _).mpr freed)

/-- `pipe2`: a failure keeps every slot, and a success fills the lowest free slot with the read
end and the next lowest with the write end of one pipe. -/
theorem ledger_pipe2 (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 293)
    (old : Agrees (pid1FdLedger pre) s) :
    ∃ r v, Syscalls.execute s.external 293 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r ∧ r.outcome = .returns v ∧
      ((v.msb = true ∧ ∀ n, SlotKept (pid1FdLedger pre n)
          (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n)) ∨
       (v = 0 ∧ ∃ rd wr id fr fw, LowestFree (pid1FdLedger pre) rd ∧ rd ≠ wr ∧
          pid1FdLedger pre wr = none ∧
          (∀ c < wr, c = rd ∨ (pid1FdLedger pre c).isSome = true) ∧
          pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) rd = some fr ∧
          fr.target = .pipe id ∧
          fr.status = OpenFlags.O_RDONLY |||
            ((Engine.syscallArguments call.entry.context).arg2.setWidth 32 &&&
              OpenFlags.O_NONBLOCK) ∧
          pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) wr = some fw ∧
          fw.target = .pipe id ∧
          fw.status = OpenFlags.O_WRONLY |||
            ((Engine.syscallArguments call.entry.context).arg2.setWidth 32 &&&
              OpenFlags.O_NONBLOCK) ∧
          ∀ n, n ≠ rd → n ≠ wr → SlotKept (pid1FdLedger pre n)
            (pid1FdLedger (pre ++ [⟨s, .reply answers, u, es⟩]) n))) := by
  obtain ⟨next, cur, init, tbl, hinit, htbl, r, ran, fin⟩ :=
    fdReply_run inv mi step pending (by rw [number]; decide)
  rw [number] at ran
  rw [next]
  obtain ⟨v, out, _, failed | ⟨value, rd, wr, id, low, ne, hrd, hwr, exc⟩⟩ :=
    pid1_pipe2_fds cur inv.endpoint.noKvm old.noReserved ran
  · refine ⟨r, v, ran, out, .inl ⟨failed.1, fun n => ?_⟩⟩
    exact old.kept hinit htbl
      ((Pid1FdsEqExcept.of_fdsEq (S := fun _ => False) failed.2).trans_fdsEq fin)
      (fun no => no)
  · obtain ⟨lowRd, belowRd, wrFree, belowWr⟩ := low init tbl hinit htbl
    obtain ⟨fr, hfr, stR, tgR⟩ :=
      fin.descriptor_forth (s := {s with external := r.kernel}) hrd
    obtain ⟨fw, hfw, stW, tgW⟩ :=
      fin.descriptor_forth (s := {s with external := r.kernel}) hwr
    refine ⟨r, v, ran, out, .inr ⟨value, rd, wr, id, fr, fw,
      old.lowestFree hinit htbl ⟨lowRd, belowRd⟩, ne, (old.none_iff hinit htbl wr).mpr wrFree,
      ?_, hfr, tgR.eq ⟨nofun, nofun, nofun⟩, stR, hfw, tgW.eq ⟨nofun, nofun, nofun⟩, stW,
      fun n n1 n2 => old.kept hinit htbl (exc.trans_fdsEq fin) (fun at_ => at_.elim n1 n2)⟩⟩
    intro c lt
    exact (belowWr c lt).imp_right fun h => (old.some_iff hinit htbl c).mpr h

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
