import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Since
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers

/-! # PID 1's descriptor calls are pending, never blocked

`fdCallsAt`: at every source, PID 1 is not blocked in an `open`, `close`, `socket` or `pipe2`,
and while one of them is pending PID 1 is the current task.

Carried from boot (PID 1 is in user mode). Across an edge, a descriptor call PID 1 carries after
it was issued by this edge (PID 1's own SYSCALL leaves it current), or it was carried before
(the Census frame), and then it was pending with PID 1 current: no edge but a reply moves a
pending call (`CallSetup.pending_nonreply_frame`), and the reply runs a handler that returns, after
which PID 1 carries no call.

The consumer: the edge that completes such a call, leaving PID 1 visible, is a reply to it
(`fdReply_of_complete`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Kept Census

/-- PID 1's descriptor calls: never blocked, and pending only while PID 1 is current. -/
structure FdCalls (s : KernelState) : Prop where
  notBlocked : ∀ t entry wait, s.external.task? pid1 = some t → t.phase = .blocked entry wait →
    (Engine.syscallNumber entry.context).toNat ∉ [2, 3, 41, 293]
  current : ∀ t entry, s.external.task? pid1 = some t → t.phase = .syscall entry →
    (Engine.syscallNumber entry.context).toNat ∈ [2, 3, 41, 293] → s.external.current = some pid1

theorem fdCalls_boot {b s} (loaded : sBoot installed gateElf b = some s) : FdCalls s := by
  obtain ⟨_, t0, hit, user⟩ := boot_pid1_process loaded
  refine ⟨fun t entry wait found phase => ?_, fun t entry found phase => ?_⟩
  · cases Option.some.inj (hit.symm.trans found)
    rw [phase] at user
    cases user
  · cases Option.some.inj (hit.symm.trans found)
    rw [phase] at user
    cases user

/-- A reply to PID 1's pending descriptor call leaves PID 1 carrying no call. -/
theorem fd_reply_clears {h s w answers u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) {prev : Task} {entry : SyscallEntry}
    (cur : s.external.current = some pid1) (was : s.external.task? pid1 = some prev)
    (ph : prev.phase = .syscall entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ [2, 3, 41, 293])
    {t : Task} {e : SyscallEntry} (found : u.external.task? pid1 = some t)
    (carries : Coverage.Carries t.phase e) : False := by
  obtain ⟨call, lookup, _, entryEq⟩ := pendingSyscall?_of cur was ph
  subst entryEq
  obtain ⟨_, found0, phase0⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found0 (.inl phase0)
  rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨tid, current, branches⟩
  · rw [cur] at idle
    cases idle
  · obtain rfl : pid1 = tid := Option.some.inj (cur.symm.trans current)
    rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
      ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
    · obtain rfl : call = call' := Option.some.inj (lookup.symm.trans pending')
      obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi lookup ran
      have returns : ∃ v, r.outcome = .returns v := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at nr
        rcases nr with n | n | n | n
        · rw [BitVec.eq_of_toNat_eq (y := (2 : BitVec 64)) n] at ran
          exact (ProcOpen.open_dispatch_frames ran).2
        · rw [BitVec.eq_of_toNat_eq (y := (3 : BitVec 64)) n] at ran
          exact (ProcOpen.close_dispatch_frames mi.sockets ran).2
        · have args := regs.socket n
          rw [BitVec.eq_of_toNat_eq (y := (41 : BitVec 64)) n] at ran
          exact (SetterFrame.SocketCreate.dispatch args.1 args.2.1 args.2.2 ran).2
        · rw [BitVec.eq_of_toNat_eq (y := (293 : BitVec 64)) n] at ran
          exact (SetterFrame.PipeCreate.dispatch ran).2
      obtain ⟨v, out⟩ := returns
      exact no_carries_after_return handled.2.1 out done found carries
    · obtain rfl := Option.some.inj (f0.symm.trans was)
      rw [ph0] at ph
      cases ph
    · obtain rfl := Option.some.inj (f0.symm.trans was)
      rw [ph0] at ph
      cases ph
    · obtain rfl := Option.some.inj (f0.symm.trans was)
      rw [ph0] at ph
      cases ph

/-- Across an edge: a descriptor call PID 1 carries after it is pending, with PID 1 current. -/
theorem fdCalls_key {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (old : FdCalls s) {t : Task} {entry : SyscallEntry}
    (found : u.external.task? pid1 = some t) (carries : Coverage.Carries t.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ [2, 3, 41, 293]) :
    t.phase = .syscall entry ∧ u.external.current = some pid1 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
      have spec := specFn inv active rfl step
      cases kind with
      | sys =>
        obtain ⟨task, e', found', phase', issued, _, _⟩ := spec
        obtain rfl := Option.some.inj (found.symm.trans found')
        obtain rfl := carries_inj (.inl phase') carries
        obtain ⟨_, _, cur, _⟩ := CallSetup.syscall_issues_context inv.endpoint.refined.machine active
          issued.site step
        exact ⟨phase', cur⟩
      | ord se np =>
        obtain ⟨row, _, _⟩ := spec
        have selU : Control.selected u :=
          ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        exact (not_carries_of_shown (Control.activeContext selU.1 selU.2) found carries).elim
    · have selU := (LiveCryptoDF.liveCrypto_step_stack inv liveC active step).2.2.1
      exact (not_carries_of_shown (Control.activeContext selU.1 selU.2) found carries).elim
  · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step
      (fun i hd sel => own ⟨i, hd, sel⟩)
    obtain ⟨prev, was, pc⟩ := frame.carries t entry found carries
    rcases pc with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
    · have cur := old.current prev entry was ph nr
      by_cases rep : ∃ a, d = .reply a
      · obtain ⟨a, rfl⟩ := rep
        exact (fd_reply_clears inv mi step cur was ph nr found carries).elim
      · obtain ⟨cur', found', _⟩ :=
          CallSetup.pending_nonreply_frame cur was ph (fun a eq => rep ⟨a, eq⟩) step
        obtain rfl := Option.some.inj (found.symm.trans found')
        exact ⟨ph, cur'⟩
    · exact absurd nr (old.notBlocked prev entry wait was ph)
    · exact (mi.pid1Ctx.not_interrupted was ph).elim

theorem fdCalls_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (old : FdCalls s) : FdCalls u := by
  refine ⟨fun t entry wait found phase nr => ?_, fun t entry found phase nr =>
    (fdCalls_key inv mi step old found (.inl phase) nr).2⟩
  have key := (fdCalls_key inv mi step old found (.inr (.inl ⟨wait, phase⟩)) nr).1
  rw [phase] at key
  cases key

/-- At every source, PID 1's descriptor calls are pending, never blocked. -/
theorem fdCallsAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : FdCalls s :=
  SourceFacts.carried (X := fun _ s => FdCalls s) (fun _ loaded => fdCalls_boot loaded)
    (fun inv src old step => fdCalls_step inv src.machine step old) inv src

/-- The edge that completes a descriptor call PID 1 carries, leaving PID 1 visible, is a reply
to that call. -/
theorem fdReply_of_complete {s d u es} (mi : MachineInv s)
    (calls : FdCalls s) (step : Engine.step P s d = .next u es) {old : Task} {entry : SyscallEntry}
    (was : s.external.task? pid1 = some old) (carries : Coverage.Carries old.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ [2, 3, 41, 293])
    {ctx : ThreadContext} (shown : Control.scrubContext u = some ctx) :
    ∃ c, fdReply ⟨s, d, u, es⟩ = some c := by
  rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
  · have cur := calls.current old entry was ph nr
    obtain ⟨call, lookup, _, entryEq⟩ := pendingSyscall?_of cur was ph
    by_cases rep : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := rep
      refine ⟨((Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context), ?_⟩
      simp only [fdReply, cur, ite_true, lookup, Option.bind_some, entryEq, nr]
    · obtain ⟨_, found', _⟩ :=
        CallSetup.pending_nonreply_frame cur was ph (fun a eq => rep ⟨a, eq⟩) step
      exact (not_carries_of_shown shown found' (.inl ph)).elim
  · exact absurd nr (calls.notBlocked old entry wait was ph)
  · exact (mi.pid1Ctx.not_interrupted was ph).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
