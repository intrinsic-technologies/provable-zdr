import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReadsAtFork
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess

/-!
# The prepare code keeps the output pipe's read end (`PrepCloseKeepsSink`)

`prepCloseKeepsSink_of` proves `PrepCloseKeepsSink` (`ReadsAtFork.lean`): from the `pipe2` that
recorded slot 1 of the active attempt to PID 1's pending fork, every descriptor call PID 1
completes is a `pipe2` or a `close` of a descriptor that holds no readable description of the
output pipe. The history after the output `pipe2` `o` splits at the clock header `push` that
`clockDeadlineFromCaller_at_pendingFork` gives:

* from `push` to the fork every edge reports no call except the clock reply (number 228), so no
  edge there completes a descriptor call;
* between `o` and `push` PID 1 is in the prepare code (premise `OutputToClock`), so it is on
  `Walk` (`good_all`, given `LaunchStarting`). There a descriptor call is the
  pending `pipe2` or the pending input `close` of `PrepStage` (`PrepStage.solo_or_pending`).
* the input `close` names a writable description (`PendingPipeClose.wrExist`). PID 1's ledger
  holds no description of the output pipe that is both readable and writable (`Simplex`): before
  `o` it holds no description of that pipe at all, since a completed `pipe2` names a fresh pipe
  (`Sub.ChildExec.allocationFresh`, `openPipeLive`); a `pipe2` installs a read-only and a write-only end, and a
  `close` only frees a slot. So the closed description is not readable, or is not on the output
  pipe.

Explicit hypotheses:
* `Pid1FdsFrame` (as for `pid1ReadsAtFork_of`);
* `LaunchStarting` (`Launch/Interface.lean`);
* `OutputToClock`: PID 1 is in the prepare code from the output
  `pipe2` up to the clock header.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Extra.ChildTrack Sub.ChildExec.Pipes Sub.Pid1OpenSites ForkHistory

/-! ## The window claim -/

/-- Explicit premise (`Launch/PrepareWalk.lean`): from the output
`pipe2`
of the attempt that forks to a later state of PID 1 at the clock header, PID 1 is in the prepare
code, or the edge reports no call. Truth: PID 1 issues the output `pipe2` in the prepare code
(the last header before it is the launch header 0x400eb5); the prepare code leaves only to the
clock header 0x4036db or to the panic path, and the panic path calls `gate_stop`, which is
terminal and reaches neither the clock header nor a fork. An edge at a clock header state before
`push` has PID 1 alone and selected, so it reports no call. -/
def OutputToClock : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {call : KernelData.PendingSyscall s.external pid1}
    {pre past rest mid : List Edge} {o e push : Edge} {i : Nat} {q : Spec.Gate.Attempt} {id : PipeId},
    Invariant installed h s w → s.external.pendingSyscall? pid1 = some call →
    Engine.syscallNumber call.entry.context = 57 →
    h = pre ++ o :: (past ++ e :: (rest ++ push :: mid)) → Pid1Prov.PipeAllocationAt pre o i 1 q id →
    (monAt installed h).active = some i → Control.selected push.before → push.before.RIP = 0x4036db →
    Sub.Pid1OpenSites.Launch.Prepare (pre ++ o :: past) e.before ∨ e.call = none

/-! ## Descriptor replies -/

/-- A completed descriptor call of PID 1 is a reply to its pending call. -/
theorem fdReply_reply {s : KernelState} {d : Decision} {u : KernelState} {es : List Event}
    {nr : Nat} {args : RawArguments} (fd : fdReply ⟨s, d, u, es⟩ = some (nr, args)) :
    ∃ answers, ∃ call : KernelData.PendingSyscall s.external pid1, d = .reply answers ∧
      s.external.current = some pid1 ∧ s.external.pendingSyscall? pid1 = some call ∧
      (Engine.syscallNumber call.entry.context).toNat = nr ∧
      Engine.syscallArguments call.entry.context = args ∧ nr ∈ [2, 3, 41, 293] := by
  cases d with
  | reply answers =>
    by_cases cur : s.external.current = some pid1
    · cases pend : s.external.pendingSyscall? pid1 with
      | none => simp [fdReply, cur, pend] at fd
      | some call =>
        by_cases mem : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293]
        · simp only [fdReply, cur, pend, Option.bind_some, ite_true, mem, Option.some.injEq,
            Prod.mk.injEq] at fd
          obtain ⟨hnr, hargs⟩ := fd
          exact ⟨answers, call, rfl, cur, rfl, hnr, hargs, hnr ▸ mem⟩
        · simp [fdReply, cur, pend] at fd
          exact (mem (by simpa using fd.1)).elim
    · simp [fdReply, cur] at fd
  | run _ => simp [fdReply] at fd
  | schedule _ => simp [fdReply] at fd
  | network _ _ => simp [fdReply] at fd
  | trigger _ _ => simp [fdReply] at fd
  | externalPipeEnd _ => simp [fdReply] at fd
  | reapExternal _ => simp [fdReply] at fd
  | resume _ _ => simp [fdReply] at fd

/-- A completed descriptor call of PID 1 is the call the edge reports. -/
theorem call_of_fdReply {e : Edge} {nr : Nat} {args : RawArguments}
    (fd : fdReply e = some (nr, args)) :
    ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = nr ∧ nr ∈ [2, 3, 41, 293] := by
  obtain ⟨sb, d, sa, ev⟩ := e
  obtain ⟨answers, call, rfl, cur, pend, num, -, mem⟩ := fdReply_reply fd
  cases hc : (Edge.mk sb (.reply answers) sa ev).call with
  | none => simp [Edge.call, cur, pend] at hc
  | some c =>
    obtain ⟨caller, cur', pend', num'⟩ := reply_pending hc
    obtain ⟨ctid, cnr, cargs, cres⟩ := c
    have tid : ctid = pid1 := Option.some.inj (cur'.symm.trans cur)
    subst tid
    obtain rfl := Option.some.inj (pend'.symm.trans pend)
    exact ⟨_, rfl, rfl, num'.symm.trans num, mem⟩

/-- PID 1 alone in user mode has no pending call. -/
theorem no_pending_of_solo {s : KernelState} (solo : Solo pid1 s)
    (call : KernelData.PendingSyscall s.external pid1) : False := by
  obtain ⟨t, ht, ph⟩ := solo.user
  have hc : s.external.task? pid1 = some call.task := Option.get_mem call.present
  rw [ht] at hc
  obtain rfl := Option.some.inj hc
  rw [Cleanup.phase_of_pending call] at ph
  cases ph

/-! ## No read-write description of the pipe -/

/-- No slot of the ledger holds a description of `pipe` with access mode `O_RDWR`. -/
def Simplex (ledger : Nat → Option OpenFile) (pipe : PipeId) : Prop :=
  ∀ n f, ledger n = some f → f.target = .pipe pipe → f.status.toNat % 4 ≠ 2

/-- A pipe end `pipe2` installs has access mode `O_RDONLY` or `O_WRONLY`, whatever the
nonblocking bit. -/
theorem end_mod {f : OpenFile} {flag x : BitVec 32} (small : flag &&& 3#32 = flag)
    (two : flag.toNat ≠ 2) (status : f.status = flag ||| (x &&& OpenFlags.O_NONBLOCK)) :
    f.status.toNat % 4 ≠ 2 := by
  have low : (flag ||| (x &&& OpenFlags.O_NONBLOCK)) &&& 3#32 = flag := by
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (OpenFlags.O_NONBLOCK &&& 3#32) = 0#32 by decide, BitVec.and_zero, BitVec.or_zero, small]
  have mod := congrArg BitVec.toNat low
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at mod
  rw [status, mod]
  exact two

/-- A readable and writable description has access mode `O_RDWR`. -/
theorem both_mod {f : OpenFile} (readable : f.Readable) (writable : f.Writable) :
    f.status.toNat % 4 = 2 := by
  rcases readable.2 with r | r <;> rcases writable.2 with w | w <;> omega

theorem simplex_kept {before after : Nat → Option OpenFile} {pipe : PipeId} {n : Nat}
    {f : OpenFile} (old : Simplex before pipe) (kept : SlotKept (before n) (after n))
    (slot : after n = some f) (target : f.target = .pipe pipe) : f.status.toNat % 4 ≠ 2 := by
  rw [slot] at kept
  cases hb : before n with
  | none =>
    rw [hb] at kept
    exact (kept : False).elim
  | some g =>
    rw [hb] at kept
    obtain ⟨st, tk⟩ := kept
    rw [target] at tk
    rw [st]
    exact old n g hb (pipe_kept_back tk)

/-- An edge whose descriptor call, if any, is a `pipe2` or a `close` keeps `Simplex`. -/
theorem simplex_step {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} {pipe : PipeId}
    (inv : Invariant installed pre s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (agrees : Agrees (pid1FdLedger pre) s)
    (kind : ∀ nr args, fdReply ⟨s, d, u, es⟩ = some (nr, args) → nr = 293 ∨ nr = 3)
    (old : Simplex (pid1FdLedger pre) pipe) : Simplex (pid1FdLedger (pre ++ [⟨s, d, u, es⟩])) pipe := by
  cases fd : fdReply ⟨s, d, u, es⟩ with
  | none =>
    rw [pid1FdLedger_snoc_other fd]
    exact old
  | some c =>
    obtain ⟨nr, args⟩ := c
    have k := kind nr args fd
    obtain ⟨answers, call, rfl, _, pend, num, _, _⟩ := fdReply_reply fd
    rcases k with k | k
    · have number : Engine.syscallNumber call.entry.context = 293 :=
        BitVec.eq_of_toNat_eq (by rw [num, k]; rfl)
      obtain ⟨_, _, _, _, outcome⟩ := ledger_pipe2 inv mi step pend number agrees
      rcases outcome with ⟨_, kept⟩ |
        ⟨_, rd, wr, _, fr, fw, _, _, _, _, frAt, _, frS, fwAt, _, fwS, kept⟩
      · intro n f slot target
        exact simplex_kept old (kept n) slot target
      · intro n f slot target
        by_cases hrd : n = rd
        · subst hrd
          rw [frAt] at slot
          obtain rfl := Option.some.inj slot
          exact end_mod (by decide) (by decide) frS
        · by_cases hwr : n = wr
          · subst hwr
            rw [fwAt] at slot
            obtain rfl := Option.some.inj slot
            exact end_mod (by decide) (by decide) fwS
          · exact simplex_kept old (kept n hrd hwr) slot target
    · have number : Engine.syscallNumber call.entry.context = 3 :=
        BitVec.eq_of_toNat_eq (by rw [num, k]; rfl)
      obtain ⟨_, _, _, _, outcome⟩ := ledger_close inv mi step pend number agrees
      rcases outcome with ⟨_, _, kept⟩ | ⟨_, _, freed, kept⟩
      · intro n f slot target
        exact simplex_kept old (kept n) slot target
      · intro n f slot target
        by_cases hn : n = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
        · subst hn
          rw [freed] at slot
          cases slot
        · exact simplex_kept old (kept n hn) slot target

/-- A stretch of the history whose descriptor calls are `pipe2`s and `close`s keeps `Simplex`. -/
theorem simplex_keep (frame : Pid1FdsFrame) {pipe : PipeId} :
    ∀ (seg : List Edge) {base post h : List Edge} {s : KernelState} {w : Cursor},
      Invariant installed h s w → h = base ++ seg ++ post →
      (∀ past x rest, seg = past ++ x :: rest →
        ∀ nr args, fdReply x = some (nr, args) → nr = 293 ∨ nr = 3) →
      Simplex (pid1FdLedger base) pipe → Simplex (pid1FdLedger (base ++ seg)) pipe
  | [], _, _, _, _, _, _, _, _, held => by simpa using held
  | e :: rest, base, post, h, s, w, inv, split, kinds, held => by
    have whole : h = base ++ e :: (rest ++ post) := by simp [split]
    obtain ⟨v, cut⟩ := inv.prefix base.length e (by rw [whole]; simp)
    rw [whole, List.take_left] at cut
    have step := (CallSetup.last_segment (whole ▸ inv.reached)).1
    have agrees := ledgerAt cut cut.sourceFacts.prefixMachine frame
    have next := simplex_step cut cut.sourceFacts.machine step agrees (kinds [] e rest rfl) held
    have later := simplex_keep frame rest (base := base ++ [e]) (post := post) inv
      (by simp [split]) (fun past x more eq => kinds (e :: past) x more (by simp [eq])) next
    simpa using later

/-- Before a completed `pipe2` names `pipe`, the ledger holds no description of it. -/
theorem simplex_fresh {pre : List Edge} {s : KernelState} {w : Cursor} {pipe : PipeId}
    (inv : Invariant installed pre s w) (agrees : Agrees (pid1FdLedger pre) s)
    (fresh : s.external.pipes.contains pipe = false) : Simplex (pid1FdLedger pre) pipe := by
  intro n g slot target
  exfalso
  obtain ⟨f, held, _, tk⟩ := agrees.held n g slot
  rw [target] at tk
  have ft := pipe_kept tk
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
  obtain ⟨_, _, _, _, _, _, opened⟩ := held
  have live := openPipeLive inv opened ft
  rw [fresh] at live
  cases live

/-- A slot held in the state is held in an agreeing ledger. -/
theorem ledger_slot {ledger : Nat → Option OpenFile} {s : KernelState} {n : Nat} {f : OpenFile}
    (agrees : Agrees ledger s) (now : descriptorFile? s pid1 n = some f) : ∃ g, ledger n = some g := by
  have now' := now
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at now'
  obtain ⟨_, ht, _, hft, _⟩ := now'
  exact agrees.ledger_of_held ht hft now

/-- The input `close` of the prepare code names no readable description of a pipe the ledger
holds no read-write description of. -/
theorem close_not_readable {pre : List Edge} {s : KernelState} {pipe id0 : PipeId} {fd0 : Nat}
    (agrees : Agrees (pid1FdLedger pre) s) (simplex : Simplex (pid1FdLedger pre) pipe)
    (pend : Proof.Launch.PendingPipeClose id0 fd0 s) :
    ∀ file, descriptorFile? s pid1 fd0 = some file → ¬ (file.target = .pipe pipe ∧ file.Readable) := by
  intro file now ⟨target, readable⟩
  obtain ⟨wr, held, _, writable⟩ := pend.wrExist
  rw [held] at now
  obtain rfl := Option.some.inj now
  obtain ⟨g, slot⟩ := ledger_slot agrees held
  obtain ⟨f, held', st, tk⟩ := agrees.held fd0 g slot
  rw [held] at held'
  obtain rfl := Option.some.inj held'
  rw [target] at tk
  apply simplex fd0 g slot (pipe_kept_back tk)
  rw [← st]
  exact both_mod readable writable

/-! ## The prepare window -/

/-- Between the output `pipe2` and the clock header, a descriptor call PID 1 completes is the
pending `pipe2` or the pending input `close` of the prepare code. -/
theorem window_kind (starting : Sub.Pid1OpenSites.Launch.LaunchStarting) (window : OutputToClock)
    {h : List Edge} {s : KernelState} {w : Cursor} {call : KernelData.PendingSyscall s.external pid1}
    {pre past rest R : List Edge} {o x push : Edge} {i : Nat} {q : Spec.Gate.Attempt} {id : PipeId}
    (inv : Invariant installed h s w) (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (split : h = pre ++ o :: (past ++ x :: (rest ++ push :: R)))
    (alloc : Pid1Prov.PipeAllocationAt pre o i 1 q id) (active : (monAt installed h).active = some i)
    (sel : Control.selected push.before) (pc : push.before.RIP = 0x4036db)
    {n : Nat} {args : RawArguments} (fd : fdReply x = some (n, args)) :
    n = 293 ∨ (n = 3 ∧ ∃ id0 fd0, Proof.Launch.PendingPipeClose id0 fd0 x.before ∧
      (args.arg1.setWidth 32).toNat = fd0) := by
  rcases window inv pending nr split alloc active sel pc with prep | quiet
  · have whole : h = (pre ++ o :: past) ++ x :: (rest ++ push :: R) := by rw [split]; simp
    obtain ⟨v, cut⟩ := inv.prefix (pre ++ o :: past).length x (by rw [whole]; simp)
    rw [whole, List.take_left] at cut
    obtain ⟨-, walk⟩ := Sub.Pid1OpenSites.Launch.good_all (fun inv => inv.sourceFacts.machine)
      (fun inv => Pid1Prov.prepInv_of_source inv inv.sourceFacts) starting cut prep
    obtain ⟨sb, d, sa, ev⟩ := x
    obtain ⟨answers, cl, rfl, _, pend, num, hargs, mem⟩ := fdReply_reply fd
    have soloFalse : Solo pid1 sb → False := fun solo => no_pending_of_solo solo cl
    cases walk with
    | pre solo => exact (soloFalse solo).elim
    | body _ body => exact (soloFalse body.solo).elim
    | panic solo => exact (soloFalse solo).elim
    | prep st =>
      rcases Sub.Pid1OpenSites.Launch.PrepStage.solo_or_pending st with
        solo | ⟨_, pend2⟩ | ⟨_, _, _, _, pendW⟩ | ⟨id0, fd0, _, pendC⟩
      · exact (soloFalse solo).elim
      · obtain ⟨c, hc, n293, _⟩ := pend2.call
        obtain rfl := Option.some.inj (pend.symm.trans hc)
        left
        rw [← num, n293]
        rfl
      · obtain ⟨c, hc, n1, _⟩ := pendW.call
        obtain rfl := Option.some.inj (pend.symm.trans hc)
        rw [n1] at num
        subst num
        simp at mem
      · obtain ⟨c, hc, n3, a1, _⟩ := pendC.call
        obtain rfl := Option.some.inj (pend.symm.trans hc)
        refine .inr ⟨by rw [← num, n3]; rfl, id0, fd0, pendC, ?_⟩
        rw [← hargs, a1, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans pendC.fd0Lt (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans pendC.fd0Lt (by decide))]
  · obtain ⟨c, hc, -⟩ := call_of_fdReply fd
    rw [quiet] at hc
    cases hc

/-! ## The leaf -/

/-- From the output allocation until the fork, the only descriptor replies are pipe
creation and the prepare code's close of its input writer. -/
theorem prepDescriptorKind (starting : Sub.Pid1OpenSites.Launch.LaunchStarting) (window : OutputToClock)
    {h s w call pre mid tail o e id i q n args}
    (inv : Invariant installed h s w) (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) (split : h = pre ++ o :: (mid ++ e :: tail))
    (alloc : Pid1Prov.PipeAllocationAt pre o i 1 q id) (active : (monAt installed h).active = some i)
    (fd : fdReply e = some (n,args)) : n = 293 ∨
      (n = 3 ∧ ∃ id0 fd0, Proof.Launch.PendingPipeClose id0 fd0 e.before ∧ (args.arg1.setWidth 32).toNat = fd0) := by
  obtain ⟨preC, reply, middle, origin, last, _, cut, caller, clockVal, -, -, -, -, -, quiet⟩ :=
    Pid1Prov.clockDeadlineFromCaller_at_pendingFork inv inv.sourceFacts pending nr
  obtain ⟨pre', push, midC, splitC, sel, pc, -, -, quietC⟩ := caller
  have whole : h = pre' ++ push :: (midC ++ reply :: (middle ++ origin :: last)) := by
    rw [cut, splitC]
    simp
  have hE := split.symm.trans whole
  rw [show pre ++ o :: (mid ++ e :: tail) = (pre ++ o :: mid) ++ e :: tail by simp] at hE
  -- an edge from the clock header on completes no descriptor call
  have late : e ∈ push :: (midC ++ reply :: (middle ++ origin :: last)) → False := by
    intro mem
    obtain ⟨c, hc, _, hn, hmem⟩ := call_of_fdReply fd
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | m | rfl | m
    · rw [(quietC e (by simp)).1] at hc
      cases hc
    · rw [(quietC e (List.mem_cons_of_mem _ m)).1] at hc
      cases hc
    · obtain ⟨_, _, _, _, _, _, _, rc, _⟩ := clockVal
      rw [rc] at hc
      obtain rfl := Option.some.inj hc
      subst hn
      simp at hmem
    · rw [(quiet e (by simp only [List.mem_append, List.mem_cons]; exact m)).1] at hc
      cases hc
  rcases List.append_eq_append_iff.mp hE with ⟨a', hpre', hrest⟩ | ⟨c', _, hrest⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hrest
      exact (late (by rw [hrest.1]; simp)).elim
    | cons x rest =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, htail⟩ := hrest
      have hwin : h = pre ++ o :: (mid ++ e :: (rest ++ push :: (midC ++ reply :: (middle ++ origin :: last)))) := by
        rw [split, htail]
      exact window_kind starting window inv pending nr hwin alloc active sel pc fd
  · exact (late (by rw [hrest]; simp)).elim

theorem prepCloseKeepsSink_of (frame : Pid1FdsFrame)
    (starting : Sub.Pid1OpenSites.Launch.LaunchStarting) (window : OutputToClock) :
    PrepCloseKeepsSink := by
  intro h s w call pre mid tail o e id i q inv pending nr split alloc active _ _
  intro nr' args fd
  rcases prepDescriptorKind starting window inv pending nr split alloc active fd with pipe | ⟨close,id0,fd0,pendC,harg⟩
  · exact .inl pipe
  refine .inr ⟨close,?_⟩
  obtain ⟨_, c, _, _, _, _, _, seen, who, nr293, created, _⟩ := alloc.record
  obtain ⟨v, cutO⟩ := inv.prefix pre.length o (by rw [split]; simp)
  rw [split, List.take_left] at cutO
  have stepO := (CallSetup.last_segment (split ▸ inv.reached)).1
  have fresh : o.before.external.pipes.contains id = false :=
    Sub.ChildExec.allocationFresh cutO cutO.sourceFacts (MachineInv.step cutO cutO.sourceFacts.machine stepO)
      stepO seen who nr293 created
  have base := simplex_fresh cutO (ledgerAt cutO cutO.sourceFacts.prefixMachine frame) fresh
  have kept := simplex_keep frame (o :: mid) (base := pre) (post := e :: tail) inv (by simp [split]) (by
    intro past x more eq n a fdx
    cases past with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      obtain ⟨c0,hc0,_,hn,_⟩ := call_of_fdReply fdx
      cases Option.some.inj (seen.symm.trans hc0)
      exact .inl (hn ▸ nr293)
    | cons y past =>
      obtain ⟨same,part⟩ := List.cons.inj eq
      subst y
      have cut : h = pre ++ o :: (past ++ x :: (more ++ e :: tail)) := by simp [split,part]
      exact (prepDescriptorKind starting window inv pending nr cut alloc active fdx).imp (fun p => p) (·.1)) base
  obtain ⟨_,cut⟩ := inv.prefix (pre ++ o :: mid).length e (by rw [split]; simp)
  have pos : h = (pre ++ o :: mid) ++ e :: tail := by simp [split]
  rw [pos,List.take_left] at cut
  rw [harg]
  exact close_not_readable (ledgerAt cut cut.sourceFacts.prefixMachine frame) (by simpa using kept) pendC

/-- `Pid1ReadsAtFork` from the three open hypotheses of this file. -/
theorem pid1ReadsAtFork_of_window (frame : Pid1FdsFrame)
    (starting : Sub.Pid1OpenSites.Launch.LaunchStarting) (window : OutputToClock) :
    Pid1ReadsAtFork :=
  pid1ReadsAtFork_of frame (prepCloseKeepsSink_of frame starting window)

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
