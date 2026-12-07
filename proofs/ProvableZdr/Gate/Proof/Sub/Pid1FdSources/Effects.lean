import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Since

/-! # What a descriptor reply does to PID 1's ledger

`fdReply_effect`: a reply that completes one of PID 1's `open`, `close`, `socket` or `pipe2` calls
returns a value `v`, leaves PID 1 showing `entry.complete v` (`reply_shown`), and changes the
ledger as the handler's effect lemma says (`Effect`): an allocating call either fails and keeps
the ledger, or takes the lowest free slot(s); a `close` either fails with `EBADF` on a free slot or
frees its slot. Outside the changed slots the new ledger keeps the old one (`Same`).

The handler's own result `r` is also returned, with every descriptor of `r.kernel` carried into
the new ledger, for facts about the opened description that the effect lemmas do not state. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Sub.Pid1OpenSites Sub.Kept ForkHistory

/-- PID 1's ledger: the description it holds in each slot. -/
abbrev Ledger := Nat → Option OpenFile

/-- Outside `S`, `L1` has free what `L0` has free and holds what `L0` holds, with the same status
and a kept target. -/
def Same (S : Nat → Prop) (L0 L1 : Ledger) : Prop :=
  ∀ n, ¬ S n → (L0 n = none → L1 n = none) ∧
    ∀ g, L0 n = some g → ∃ f, L1 n = some f ∧ f.status = g.status ∧ TargetKept g.target f.target

/-- An allocating call: it fails and keeps the ledger, or returns the lowest free slot, now held
on a description with `P`. -/
def Allocated (P : OpenFile → Prop) (v : BitVec 64) (L0 L1 : Ledger) : Prop :=
  (v.msb = true ∧ (v.setWidth 32).msb = true ∧ Same (fun _ => False) L0 L1) ∨
  ∃ fd g, v = BitVec.ofNat 64 fd ∧ L0 fd = none ∧ (∀ c < fd, L0 c ≠ none) ∧ L1 fd = some g ∧ P g ∧
    Same (· = fd) L0 L1

/-- `close(k)`: `EBADF` on a free slot, keeping the ledger, or `0`, freeing slot `k`. -/
def Closed (k : Nat) (v : BitVec 64) (L0 L1 : Ledger) : Prop :=
  (v = Errno.EBADF.result ∧ L0 k = none ∧ Same (fun _ => False) L0 L1) ∨
  (v = 0 ∧ L1 k = none ∧ Same (· = k) L0 L1)

/-- `pipe2`: it fails and keeps the ledger, or returns `0` with the read end in the lowest free
slot and the write end in the next one. -/
def Piped (flags v : BitVec 64) (L0 L1 : Ledger) : Prop :=
  (v.msb = true ∧ Same (fun _ => False) L0 L1) ∨
  (v = 0 ∧ ∃ rd wr id g g', rd ≠ wr ∧ L0 rd = none ∧ (∀ c < rd, L0 c ≠ none) ∧ L0 wr = none ∧
    (∀ c < wr, c = rd ∨ L0 c ≠ none) ∧ L1 rd = some g ∧ L1 wr = some g' ∧
    g.target = .pipe id ∧ g'.target = .pipe id ∧
    g.status = OpenFlags.O_RDONLY ||| ((flags.setWidth 32) &&& OpenFlags.O_NONBLOCK) ∧
    g'.status = OpenFlags.O_WRONLY ||| ((flags.setWidth 32) &&& OpenFlags.O_NONBLOCK) ∧
    Same (fun n => n = rd ∨ n = wr) L0 L1)

/-- The effect of a descriptor call with number `nr`, arguments `raw` and return value `v`. -/
structure Effect (nr : Nat) (raw : RawArguments) (v : BitVec 64) (L0 L1 : Ledger) : Prop where
  opened : nr = 2 → Allocated (fun _ => True) v L0 L1
  closed : nr = 3 → Closed (raw.arg1.setWidth 32).toNat v L0 L1
  socketed : nr = 41 → Allocated (fun g => ∃ id, g.target = .socket id) v L0 L1
  piped : nr = 293 → Piped raw.arg2 v L0 L1

/-! ## Slots and descriptors -/

theorem descriptor_none_of_free {s : KernelState} {n : Nat} (free : Pid1SlotFree s n) :
    descriptorFile? s pid1 n = none := by
  cases got : descriptorFile? s pid1 n with
  | none => rfl
  | some f =>
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at got
    obtain ⟨init, hinit, tbl, htbl, entry, hslot, _⟩ := got
    have h := free init tbl hinit htbl
    unfold FileTable.occupied at h
    rw [hslot] at h
    simp at h

theorem occupied_of_descriptor {s : KernelState} {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) {n : Nat} {f : OpenFile}
    (got : descriptorFile? s pid1 n = some f) : tbl.occupied n = true := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨init', hinit', tbl', htbl', entry, hslot, _⟩ := got
  obtain rfl := Option.some.inj (hinit.symm.trans hinit')
  obtain rfl := Option.some.inj (htbl.symm.trans htbl')
  unfold FileTable.occupied
  rw [hslot]
  rfl

theorem ledgerNone_of_descriptor {L : Ledger} {s : KernelState} (agrees : Agrees L s) {n : Nat}
    (none_ : descriptorFile? s pid1 n = none) : L n = none := by
  cases got : L n with
  | none => rfl
  | some g =>
    obtain ⟨f, hf, _, _⟩ := agrees.held n g got
    rw [none_] at hf
    cases hf

theorem ledgerNone_of_unoccupied {L : Ledger} {s : KernelState} (agrees : Agrees L s)
    {init : Task} {tbl : FileTable} (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) {n : Nat}
    (vacant : tbl.occupied n = false) : L n = none := by
  cases got : L n with
  | none => rfl
  | some g =>
    obtain ⟨f, hf, _, _⟩ := agrees.held n g got
    rw [occupied_of_descriptor hinit htbl hf] at vacant
    cases vacant

theorem ledgerSome_of_occupied {L : Ledger} {s : KernelState} (agrees : Agrees L s)
    {init : Task} {tbl : FileTable} (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl) {n : Nat}
    (taken : tbl.occupied n = true) : L n ≠ none := by
  intro free
  have h := agrees.free n free init tbl hinit htbl
  rw [taken] at h
  cases h

/-- The ledger of the state after a change outside `S` keeps the ledger before. -/
theorem same_of_except {L : Ledger} {s u : KernelState} {k : KernelData} {S : Nat → Prop}
    (agrees : Agrees L s) {init : Task} {tbl : FileTable}
    (hinit : s.external.task? pid1 = some init)
    (htbl : s.external.fileTable? init.fileTable = some tbl)
    (exc : Pid1FdsEqExcept S s.external k) (fin : Pid1FdsEq k u.external) :
    Same S L (fun n => descriptorFile? u pid1 n) := by
  have e : Pid1FdsEqExcept S s.external u.external := exc.trans_fdsEq fin
  intro n hns
  refine ⟨fun free => descriptor_none_of_free ((e.slotFree_iff hinit htbl hns).mpr
    (agrees.free n free)), fun g held => ?_⟩
  obtain ⟨f, hf, hst, htg⟩ := agrees.held n g held
  obtain ⟨f', hf', hst', htg'⟩ := e.descriptor_forth hns hf
  exact ⟨f', hf', hst'.trans hst, htg.trans htg'⟩

/-! ## The context after a returning reply -/

/-- After a returning completion PID 1 shows the completed call's context with the value. -/
theorem reply_shown {s u es v} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns v) (done : Engine.completeSyscall P s pid1 r = .next u es) :
    ∃ c : KernelData.PendingSyscall r.kernel pid1, r.kernel.pendingSyscall? pid1 = some c ∧
      ∀ ctx, Control.scrubContext u = some ctx → ctx = c.entry.complete v := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
  split at done <;> try contradiction
  -- `completeSyscall`: a returned restart code is one of two gaps.
  split at done
  · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at done
  | some c =>
    simp only [pending] at done
    refine ⟨c, rfl, ?_⟩
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c (Engine.returnFromSyscall c.entry v)
    have cap := (privconst% ProvableZdr.Gate.Census.NonPid1Frame
      ProvableZdr.Gate.Proof.Census.default_delivery_capture) live done
    have inst : ThreadContext.capture
        (Engine.resumeSyscall {s with external := r.kernel} c
          (Engine.returnFromSyscall c.entry v)) = c.entry.complete v := by
      unfold Engine.resumeSyscall Engine.returnFromSyscall
      exact (privconst% ProvableZdr.Gate.Census.NonPid1Frame
        ProvableZdr.Gate.Proof.Census.capture_install_eq) (c.entry.complete v) {s with external := r.kernel}
    intro ctx shown
    cases found : u.external.task? pid1 with
    | none => simp [Control.scrubContext, found, bind, Option.bind] at shown
    | some t =>
      obtain ⟨prev, was, kept⟩ := (Coverage.Kept.default_delivery live done).saved t found
      change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some prev at was
      rw [task?_setTask] at was
      simp only [ite_true, Option.some.injEq] at was
      subst prev
      cases ph : t.phase with
      | user =>
        by_cases cur : u.external.current = some pid1
        · simp [Control.scrubContext, found, ph, cur, bind, Option.bind] at shown
          rw [← Option.some.inj shown, cap, inst]
        · simp [Control.scrubContext, found, ph, cur, guard, pure, failure, Alternative.failure, bind,
            Option.bind] at shown
      | parked c' =>
        rw [ph] at kept
        rcases kept with bad | ⟨_, _, carries, _⟩
        · cases bad
        · rcases carries with bad | ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
      | _ => simp [Control.scrubContext, found, ph, bind, Option.bind] at shown

/-- A handler keeps the entry of the call it completes. -/
theorem pending_entry_kept {k k' : KernelData} (kept : Coverage.Kept k k')
    (call : KernelData.PendingSyscall k pid1) (c : KernelData.PendingSyscall k' pid1) :
    c.entry = call.entry := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, found', phase'⟩ := pendingSyscall_lookup c
  obtain ⟨prev, was, pk⟩ := kept.saved c.task found'
  obtain rfl := Option.some.inj (was.symm.trans found)
  rw [phase, phase'] at pk
  rcases pk with same | ⟨_, bad⟩
  · exact (Task.Phase.syscall.inj same).symm
  · cases bad

/-! ## The effect -/

/-- A reply that changes PID 1's ledger: the call, the handler's result and its value, the
context PID 1 then shows, and the ledger's change. -/
theorem fdReply_effect {pre s w d u es c} (inv : Invariant installed pre s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (fd : fdReply ⟨s, d, u, es⟩ = some c)
    (old : Agrees (pid1FdLedger pre) s) :
    ∃ (call : KernelData.PendingSyscall s.external pid1) (answers : List Syscalls.Answer)
      (r : Syscalls.Result) (v : BitVec 64),
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      r.outcome = .returns v ∧
      (∀ ctx, Control.scrubContext u = some ctx → ctx = call.entry.complete v) ∧
      (∀ n f, descriptorFile? {s with external := r.kernel} pid1 n = some f →
        ∃ g, pid1FdLedger (pre ++ [⟨s, d, u, es⟩]) n = some g ∧ g.status = f.status ∧
          TargetKept f.target g.target) ∧
      Effect (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context)
        v (pid1FdLedger pre) (pid1FdLedger (pre ++ [⟨s, d, u, es⟩])) := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, _, ⟨tbl, tableOf⟩, _⟩ :=
    KernelFrame.task_resources facts.tasks initFound (by simp [Task.holdsResources, initAlive])
  rw [pid1FdLedger_snoc_call fd]
  cases d with
  | run _ | schedule _ | resume _ _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ =>
    simp [fdReply] at fd
  | reply answers =>
  simp only [fdReply] at fd
  split at fd
  · rename_i cur
    obtain ⟨call, pending, listed⟩ := Option.bind_eq_some_iff.mp fd
    split at listed
    · rename_i member
      rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, current, branches⟩
      · rw [cur] at idle
        cases idle
      · obtain rfl : pid1 = t := Option.some.inj (cur.symm.trans current)
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
          ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
        · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
          obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi pending ran
          have fin : Pid1FdsEq r.kernel u.external :=
            (Pid1FdsEq.TablesOpenEq.completeSyscall handled.2.1 handled.2.2 done).toPid1FdsEq
          have forth : ∀ n f, descriptorFile? {s with external := r.kernel} pid1 n = some f →
              ∃ g, descriptorFile? u pid1 n = some g ∧ g.status = f.status ∧
                TargetKept f.target g.target :=
            fun _ _ hf => Pid1FdsEq.descriptor_forth (s := {s with external := r.kernel}) fin hf
          have shownOf : ∀ v, r.outcome = .returns v →
              ∀ ctx, Control.scrubContext u = some ctx → ctx = call.entry.complete v := by
            intro v out ctx shown
            obtain ⟨c', _, eq⟩ := reply_shown handled.2.1 out done
            rw [eq ctx shown, pending_entry_kept handled.1 call c']
          have noKvm := inv.endpoint.noKvm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with nr | nr | nr | nr
          · -- open
            have number : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
            have ran' := ran
            rw [number] at ran'
            obtain ⟨v, out, _, failed | ⟨fd, f, rfl, low, installed, exc⟩⟩ :=
              pid1_open_execute cur noKvm old.noReserved ran'
            · refine ⟨call, answers, r, v, ran, out, shownOf v out, forth, ⟨fun _ => ?_,
                fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
              exact .inl ⟨failed.1, failed.2.1, same_of_except old initFound tableOf (.of_fdsEq failed.2.2) fin⟩
            · refine ⟨call, answers, r, _, ran, out, shownOf _ out, forth, ⟨fun _ => ?_,
                fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
              obtain ⟨vacant, below⟩ := low init tbl initFound tableOf
              obtain ⟨g, hg, _, _⟩ := forth fd f installed
              exact .inr ⟨fd, g, rfl, ledgerNone_of_unoccupied old initFound tableOf vacant,
                fun c lt => ledgerSome_of_occupied old initFound tableOf (below c lt), hg, trivial,
                same_of_except old initFound tableOf exc fin⟩
          · -- close
            have number : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq nr
            have ran' := ran
            rw [number] at ran'
            obtain ⟨v, out, _, _, _, ⟨rfl, same, none_⟩ | ⟨rfl, freed, exc, _⟩⟩ :=
              pid1_close_execute cur noKvm mi.sockets old.noReserved ran'
            · refine ⟨call, answers, r, _, ran, out, shownOf _ out, forth, ⟨fun h => by omega,
                fun _ => ?_, fun h => by omega, fun h => by omega⟩⟩
              exact .inl ⟨rfl, ledgerNone_of_descriptor old none_,
                same_of_except old initFound tableOf (.of_fdsEq same) fin⟩
            · refine ⟨call, answers, r, _, ran, out, shownOf _ out, forth, ⟨fun h => by omega,
                fun _ => ?_, fun h => by omega, fun h => by omega⟩⟩
              obtain ⟨init', hinit', hft', _⟩ := exc.task init initFound
              obtain ⟨tbl', htbl', _, _⟩ := exc.table init tbl initFound tableOf
              have htblR : r.kernel.fileTable? init'.fileTable = some tbl' := hft'.symm ▸ htbl'
              have freeU := (Pid1FdsEq.slotFree_iff (s := {s with external := r.kernel}) fin
                hinit' htblR _).mpr freed
              exact .inr ⟨rfl, descriptor_none_of_free freeU,
                same_of_except old initFound tableOf exc fin⟩
          · -- socket
            have number : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq nr
            have ran' := ran
            rw [number] at ran'
            obtain ⟨v, out, _, _, ⟨msb, msb32, same⟩ | ⟨fd, id, status, rfl, low, installed, exc⟩⟩ :=
              pid1_socket_execute cur noKvm old.noReserved ran'
            · refine ⟨call, answers, r, v, ran, out, shownOf v out, forth, ⟨fun h => by omega,
                fun h => by omega, fun _ => ?_, fun h => by omega⟩⟩
              exact .inl ⟨msb, msb32, same_of_except old initFound tableOf (.of_fdsEq same) fin⟩
            · refine ⟨call, answers, r, _, ran, out, shownOf _ out, forth, ⟨fun h => by omega,
                fun h => by omega, fun _ => ?_, fun h => by omega⟩⟩
              obtain ⟨vacant, below⟩ := low init tbl initFound tableOf
              obtain ⟨g, hg, _, htg⟩ := forth fd _ installed
              have target : g.target = .socket id :=
                htg.eq ⟨fun _ => nofun, fun _ => nofun, fun _ => nofun⟩
              exact .inr ⟨fd, g, rfl, ledgerNone_of_unoccupied old initFound tableOf vacant,
                fun c lt => ledgerSome_of_occupied old initFound tableOf (below c lt), hg, ⟨id, target⟩,
                same_of_except old initFound tableOf exc fin⟩
          · -- pipe2
            have number : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq nr
            have ran' := ran
            rw [number] at ran'
            obtain ⟨v, out, _, ⟨msb, same⟩ | ⟨rfl, rd, wr, id, low, ne, hrd, hwr, exc⟩⟩ :=
              pid1_pipe2_fds cur noKvm old.noReserved ran'
            · refine ⟨call, answers, r, v, ran, out, shownOf v out, forth, ⟨fun h => by omega,
                fun h => by omega, fun h => by omega, fun _ => ?_⟩⟩
              exact .inl ⟨msb, same_of_except old initFound tableOf (.of_fdsEq same) fin⟩
            · refine ⟨call, answers, r, _, ran, out, shownOf _ out, forth, ⟨fun h => by omega,
                fun h => by omega, fun h => by omega, fun _ => ?_⟩⟩
              obtain ⟨rdFree, rdBelow, wrFree, wrBelow⟩ := low init tbl initFound tableOf
              obtain ⟨g, hg, gst, gtg⟩ := forth rd _ hrd
              obtain ⟨g', hg', gst', gtg'⟩ := forth wr _ hwr
              refine .inr ⟨rfl, rd, wr, id, g, g', ne, ledgerNone_of_unoccupied old initFound tableOf rdFree,
                fun c lt => ledgerSome_of_occupied old initFound tableOf (rdBelow c lt),
                ledgerNone_of_unoccupied old initFound tableOf wrFree, fun c lt => ?_, hg, hg',
                gtg.eq ⟨fun _ => nofun, fun _ => nofun, fun _ => nofun⟩,
                gtg'.eq ⟨fun _ => nofun, fun _ => nofun, fun _ => nofun⟩, gst, gst',
                same_of_except old initFound tableOf exc fin⟩
              rcases wrBelow c lt with eq | taken
              · exact .inl eq
              · exact .inr (ledgerSome_of_occupied old initFound tableOf taken)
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
  · cases fd

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
