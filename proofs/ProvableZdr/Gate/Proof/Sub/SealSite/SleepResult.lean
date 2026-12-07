import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
import ProvableZdr.Gate.Contracts.Reply.QuietDecisions
import ProvableZdr.Gate.Contracts.Launch.Sleep

/-! The results of PID 1's `clock_nanosleep` (piece 4 (c)).

A completed PID-1 call numbered 230 returns 0 or a negative errno (`pid1_sleep_result`):
* a reply runs `Time.Nanosleep.execute`, which returns only `EINVAL` or `EFAULT`, or blocks; a
  blocked call has no result, since PID 1's task is blocked after the edge;
* a resume of PID 1's blocked call is the expiry of its sleep, which returns 0
  (`Cleanup.pid1_sleep_resume_packet`). The saved entry of a blocked PID-1 call numbered 230
  waits on a sleep: `KernelStop.pid1WaitArgs` fixes the number of every other wait but the VSOCK
  send, and a blocked PID-1 sender's entry is the write syscall. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

/-- `Time.Nanosleep.execute` returns only negative errnos. -/
theorem sleep_returns_neg {c last : Context} {v : BitVec 64} (args : Time.Nanosleep.Arguments)
    (ran : (Time.Nanosleep.execute args).run c = .ok (.returns v, last)) : v.toInt < 0 := by
  unfold Time.Nanosleep.execute at ran
  obtain ⟨clock, first, _, next⟩ := run_bind_ok ran
  cases clock with
  | none => cases next; decide
  | some clock =>
    obtain ⟨stamp, second, _, rest⟩ := run_bind_ok next
    cases stamp with
    | none => cases rest; decide
    | some ts =>
      dsimp only at rest
      split at rest
      · cases rest; decide
      obtain ⟨_, mid, _, late⟩ := run_bind_ok rest
      split at late
      · cases (block_run_frame late).1
      · obtain ⟨_, _, _, remaining⟩ := run_bind_ok late
        obtain ⟨_, _, _, blocked⟩ := run_bind_ok remaining
        cases (block_run_frame blocked).1

/-- `Time.Nanosleep.execute` returns or blocks. -/
theorem sleep_run_shape {c last : Context} {out : Outcome} (args : Time.Nanosleep.Arguments)
    (ran : (Time.Nanosleep.execute args).run c = .ok (out, last)) :
    (∃ v, out = .returns v) ∨ out = .blocked := by
  unfold Time.Nanosleep.execute at ran
  obtain ⟨clock, first, _, next⟩ := run_bind_ok ran
  cases clock with
  | none => cases next; exact .inl ⟨_, rfl⟩
  | some clock =>
    obtain ⟨stamp, second, _, rest⟩ := run_bind_ok next
    cases stamp with
    | none => cases rest; exact .inl ⟨_, rfl⟩
    | some ts =>
      dsimp only at rest
      split at rest
      · cases rest; exact .inl ⟨_, rfl⟩
      obtain ⟨_, mid, _, late⟩ := run_bind_ok rest
      split at late
      · exact .inr (block_run_frame late).1
      · obtain ⟨_, _, _, remaining⟩ := run_bind_ok late
        obtain ⟨_, _, _, blocked⟩ := run_bind_ok remaining
        exact .inr (block_run_frame blocked).1

/-- A reply's call: the selected task's pending syscall, and the result read from its task after
the edge. -/
theorem call_reply {s u : KernelState} {answers : List Answer} {es : List Event} {c : Call}
    (hc : (Edge.mk s (.reply answers) u es).call = some c) :
    ∃ tid call, s.external.current = some tid ∧ s.external.pendingSyscall? tid = some call ∧
      c.tid = tid ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.result = (do
        let t ← u.external.task? tid
        match t.phase with
        | .user => some ((Machine.ThreadContext.capture u).get .rax)
        | .parked ctx => some (ctx.get .rax)
        | _ => none).map BitVec.toInt := by
  unfold Edge.call at hc
  cases hcur : s.external.current with
  | none => simp [hcur, bind, Option.bind] at hc
  | some tid =>
    cases hp : s.external.pendingSyscall? tid with
    | none => simp [hcur, hp, bind, Option.bind] at hc
    | some call =>
      simp only [hcur, hp, bind, Option.bind, pure] at hc
      cases hc
      exact ⟨tid, call, rfl, hp, rfl, rfl, rfl⟩

/-- A resume's call: the blocked task's saved entry. -/
theorem call_resume {s u : KernelState} {tid : Tid} {answers : List Answer} {es : List Event} {c : Call}
    (hc : (Edge.mk s (.resume tid answers) u es).call = some c) :
    ∃ t entry wait, s.external.task? tid = some t ∧ t.phase = .blocked entry wait ∧
      c.tid = tid ∧ c.nr = (Engine.syscallNumber entry.context).toNat := by
  unfold Edge.call at hc
  cases ht : s.external.task? tid with
  | none => simp [ht, bind, Option.bind] at hc
  | some t =>
    cases hph : t.phase with
    | blocked entry wait =>
      simp only [ht, hph, bind, Option.bind, pure] at hc
      cases hc
      exact ⟨t, entry, wait, rfl, hph, rfl, rfl⟩
    | _ => simp [ht, hph, bind, Option.bind] at hc


/-- An accepted reply to PID 1's pending `clock_nanosleep` that leaves a result returned a
negative errno. -/
theorem reply_sleep_result {s u : KernelState} {answers : List Answer} {es : List Event} {c : Call}
    {n : Int} (mi : MachineInv s) (ran : Engine.step P s (.reply answers) = .next u es)
    (hc : (Edge.mk s (.reply answers) u es).call = some c)
    (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some n) : n < 0 := by
  obtain ⟨t0, caller, cur, pend, ct, cnr, cres⟩ := call_reply hc
  rw [tid] at ct
  subst ct
  cases KernelFrame.reply mi ran with
  | @syscall t call r pending ran' done_ _ _ _ _ init _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨curT, foundT, _⟩ := pendingSyscall_lookup call
    rw [cur] at curT
    cases Option.some.inj curT
    rw [pend] at pending
    cases Option.some.inj pending
    have num : Engine.syscallNumber caller.entry.context = 230 :=
      BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
    rw [num] at ran'
    have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute
        (Time.Nanosleep.Arguments.decode raw))) := rfl
    obtain ⟨last, body, _, tasksEq, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran'
    have shape := KernelFrame.stack_retries
      (Q := fun out k => (∃ v, out = .returns v ∧ v.toInt < 0 ∧ k.tasks = s.external.tasks) ∨
        out = .blocked)
      (fun {c' u' value} growth run => by
        rcases sleep_run_shape _ run with ⟨v, rfl⟩ | blk
        · refine .inl ⟨v, rfl, sleep_returns_neg _ run, ?_⟩
          rw [(privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
            ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_return_kernel) _ run]
          exact growth.quiet.tasks
        · exact .inr blk) body
    rcases shape with ⟨v, out, neg, tasks⟩ | blk
    · have same : r.kernel.task? pid1 = s.external.task? pid1 := by
        simp only [KernelData.task?, tasksEq, tasks]
      have quietR : (r.kernel.task? pid1).all (fun t => !t.signalPending) := by
        rw [same, foundT]; simp [mi.pid1.pid1Quiet.not_pending foundT]
      obtain ⟨rax, ph⟩ := completeSyscall_quiet_result out quietR done_
      cases hu : u.external.task? pid1 with
      | none => rw [hu] at ph; cases ph
      | some tu =>
        rw [hu] at ph
        have ph' : tu.phase = .user := Option.some.inj ph
        rw [hu] at cres
        simp only [bind, Option.bind, ph', Option.map_some, rax] at cres
        rw [cres] at res
        cases res
        exact neg
    · obtain ⟨_, timer, growth, rows⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) caller ran' blk
      obtain ⟨fields, ⟨restart, row⟩, _⟩ := rows
      have curR : r.kernel.current = some pid1 :=
        (congrArg KernelData.current fields).trans (growth.quiet.current.trans caller.selected)
      simp only [Engine.completeSyscall, Rseq.guardTransition,
        Quiet.areasKept_of_source mi.childCalls.rseq, ite_true, blk, curR, beq_self_eq_true,
        Bool.and_true] at done_
      have blockedU : ∃ tu e w, u.external.task? pid1 = some tu ∧ tu.phase = .blocked e w := by
        split at done_
        · cases done_
          exact ⟨{caller.task with phase := .blocked caller.entry (.sleep timer), restartBlock := restart},
            caller.entry, .sleep timer, row, rfl⟩
        · simp only [row] at done_
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at done_
          cases done_
          let tb : Task := {caller.task with phase := .blocked caller.entry (.sleep timer), restartBlock := restart}
          refine ⟨Rseq.scheduleRefresh tb, caller.entry, .sleep timer, ?_, ?_⟩
          · change (r.kernel.modifyTask pid1 _).task? pid1 = _
            simp [task?_modifyTask, row, tb]
          · first | rfl | simp [Rseq.scheduleRefresh]
      obtain ⟨tu, e, w, hu, ph⟩ := blockedU
      rw [hu] at cres
      simp only [bind, Option.bind, ph, Option.map_none] at cres
      rw [cres] at res
      cases res
  | exit r current found phase =>
    exfalso
    obtain ⟨curT, foundT, phT⟩ := pendingSyscall_lookup caller
    rw [curT] at current
    cases Option.some.inj current
    rw [foundT] at found
    cases Option.some.inj found
    rw [phT] at phase
    cases phase
  | start current found phase =>
    exfalso
    obtain ⟨curT, foundT, phT⟩ := pendingSyscall_lookup caller
    rw [curT] at current
    cases Option.some.inj current
    rw [foundT] at found
    cases Option.some.inj found
    rw [phT] at phase
    cases phase


theorem number_ne {e : SyscallEntry} {m : BitVec 64} (num : (Engine.syscallNumber e.context).toNat = 230)
    (h : Engine.syscallNumber e.context = m) (hm : m.toNat ≠ 230) : False := hm (h ▸ num)

/-- An accepted resume of PID 1's blocked call numbered 230 returns 0: the call waits on a
sleep, and the resume is its expiry. -/
theorem resume_sleep_result {h : List Edge} {s u : KernelState} {t0 : Tid} {answers : List Answer}
    {es : List Event} {c : Call} {n : Int} (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (ran : Engine.step P s (.resume t0 answers) = .next u es)
    (hc : (Edge.mk s (.resume t0 answers) u es).call = some c)
    (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some n) : n = 0 := by
  obtain ⟨t, entry, wait, found, phase, ct, cnr⟩ := call_resume hc
  rw [tid] at ct
  subst ct
  have args := Extra.KernelStop.pid1WaitArgs stop found phase
  have num : (Engine.syscallNumber entry.context).toNat = 230 := cnr ▸ nr
  cases wait with
  | sleep timer =>
    have off := pid1_resume_off_cpu found phase ran
    obtain ⟨sec, ns, time, rfl, fits, sample, due⟩ := Cleanup.pid1_sleep_resume_packet mi.pid1.noKvm
      found phase off (mi.pid1.pid1Quiet.not_pending found) ran
    obtain ⟨_, call⟩ := deadline_expiry_call mi.pid1.noKvm found phase off fits sample due ran
    rw [call] at hc
    cases hc
    cases res
    rfl
  | socket sk =>
    exfalso
    cases sk <;> (try (rename_i v; cases v)) <;> (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact absurd ((mi.pid1Ctx.blocked_send_number found phase).symm.trans num) (by decide)
        | exact number_ne num args (by decide)
        | exact number_ne num args.1 (by decide)
  | _ =>
    exfalso
    (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact number_ne num args (by decide)
        | exact number_ne num args.1 (by decide)

/-- A completed PID-1 call numbered 230 returns 0 or a negative errno. -/
theorem pid1_sleep_result {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    {c : Call} {n : Int} (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (ran : Engine.step P s d = .next u es) (hc : (Edge.mk s d u es).call = some c)
    (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some n) : n = 0 ∨ n < 0 := by
  cases d with
  | reply answers => exact .inr (reply_sleep_result mi ran hc tid nr res)
  | resume t answers => exact .inl (resume_sleep_result mi stop ran hc tid nr res)
  | _ => simp [Edge.call] at hc

end ProvableZdr.Gate.Proof.Sub.SealSite
