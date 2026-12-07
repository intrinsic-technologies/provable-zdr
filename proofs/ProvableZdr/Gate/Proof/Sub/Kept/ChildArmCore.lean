import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # PID 1's fork reply at the wrapper's RET, from the source facts

The part of `ChildArm.lean` up to `fork_reply_before`, with the engine's parts taken from the
source facts (`parts_of_src`, `src_prefix`) instead of `Invariant.sourceFacts`:
`forkEntry_current_src`, `own_not_400216_src` and `fork_reply_before_src`. `ChildArm.lean` keeps
the history-induction forms under their old names. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## Program facts -/

theorem call_len_4037a5 : gateCallLength 0x4037a5 = some 5 := by decide +kernel

theorem fork_only_row : Coverage.syscallRows.all (fun r => r.2 != 57 || r.1 == 0x400214) = true := by
  decide +kernel

/-- The flow of a measured instruction does not land on `t`. -/
def avoids (t : Nat) : Nat × Flow → Bool
  | (_, .next ts) => !ts.contains t
  | (_, .call a c) => a != t && c != t
  | _ => true

/-- No measured instruction other than the fork SYSCALL lands on `0x400216`. -/
theorem flows_avoid_400216 : successors.all (avoids 0x400216) = true := by decide +kernel

theorem crypto_avoid_400216 : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x400216) = true := by
  decide +kernel

/-- The kind of a measured instruction is a RET's. -/
def isRetKind : StepKind → Bool
  | .ord .retPop .ret => true
  | _ => false

theorem isRetKind_eq {k : StepKind} (ok : isRetKind k = true) : k = .ord .retPop .ret := by
  cases k with
  | sys => simp [isRetKind] at ok
  | ord se np => cases se <;> cases np <;> simp_all [isRetKind]

theorem kind_400216 : All.allEntries.all (fun p => p.1 != 0x400216 || isRetKind p.2) = true := by
  decide +kernel

/-! ## PID 1's saved fork call -/

/-- While PID 1's fork entry is saved, PID 1 is the current task: only its own SYSCALL at
`0x400214` introduces the entry, no other decision than a reply moves a current task with a
pending call, and the reply to a fork returns PID 1 to user mode. -/
theorem forkEntry_current_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    {entry : SyscallEntry}
    (saved : Contracts.Reply.SavedEntry s entry) (nr : Engine.syscallNumber entry.context = 57) :
    s.external.current = some pid1 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    obtain ⟨t, found, user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u, hit, phase⟩ := saved
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    rcases phase with eq | ⟨_, eq⟩ <;> contradiction
  | @snoc hist src d dst es _ step ih =>
    let e : Edge := ⟨src, d, dst, es⟩
    obtain ⟨v, archived⟩ := inv.prefix hist.length e (by simp [e])
    have before : Invariant installed hist src v := by simpa using archived
    obtain ⟨⟨mi0, extra⟩, _⟩ := sf.past (pre := hist) (x := e) (tail := []) rfl
    have sfB : SourceFacts hist src := ⟨mi0, extra, fun {p x tail} part =>
      sf.past (pre := p) (tail := tail ++ [e]) (by simp [part, e])⟩
    have mi : MachineInv src := sfB.machine
    have nr57 : (Engine.syscallNumber entry.context).toNat = 57 := by rw [nr]; rfl
    by_cases prior : Contracts.Reply.SavedEntry src entry
    · have cur := ih before sfB prior
      obtain ⟨t, found, phase⟩ := prior
      have pend : t.phase = .syscall entry := by
        rcases phase with p | ⟨wait, b⟩
        · exact p
        · exact absurd nr57 (mi.pid1Ctx.blocked_number found b)
      by_cases isReply : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := isReply
        obtain ⟨call, pending, _, same⟩ := pendingSyscall?_of cur found pend
        obtain ⟨_, _, _, user, _⟩ := fork_reply_returns_user before pending (same ▸ nr) step
        obtain ⟨u, hit, tag⟩ := saved
        rw [hit, Option.map_some] at user
        rw [Option.some.inj user] at tag
        rcases tag with eq | ⟨_, eq⟩ <;> contradiction
      · exact (pending_nonreply_frame cur found pend (fun a eq => isReply ⟨a, eq⟩) step).1
    · have interval : Contracts.Reply.EntryInterval (hist ++ [e]) entry hist e [] :=
        ⟨rfl, step, prior, saved, by simp⟩
      obtain ⟨pc, record, back⟩ := interval.issuedSaved before mi
      obtain ⟨i, decision, on, loc⟩ := parentInstruction_source record
      have miD : MachineInv dst := sf.machine
      obtain ⟨t, found, phase⟩ := saved
      have pend : t.phase = .syscall entry := by
        rcases phase with p | ⟨wait, b⟩
        · exact p
        · exact absurd nr57 (miD.pid1Ctx.blocked_number found b)
      obtain ⟨pc', ret', regs, _, _⟩ := miD.pid1Ctx.pending found pend
      have row := List.all_eq_true.mp fork_only_row _ regs.row
      simp only [nr57, bne_self_eq_false, Bool.false_or, beq_iff_eq] at row
      have same : pc = pc' := by
        have two : pc + 2 = pc' + 2 := back.symm.trans ret'
        have := congrArg (fun x : BitVec 64 => x - 2) two
        simpa only [BitVec.add_sub_cancel] using this
      have pcEq : src.RIP = 0x400214 := by
        rw [loc, same]
        exact BitVec.eq_of_toNat_eq row
      change d = .run i at decision
      subst decision
      obtain ⟨t0, _, actual⟩ := launch_syscall_entry before on (Or.inl pcEq) i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
      simpa [Syscall.pending] using on.1

/-! ## The arrival at the fork wrapper's RET is the fork reply -/

/-- PID 1's own instruction never shows PID 1 at `0x400216`: the only measured flow into it is
the SYSCALL's, which leaves PID 1 in the kernel. -/
theorem own_not_400216_src {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) : ¬ parentAt u 0x400216 := by
  rintro ⟨ctx, shown, rip⟩
  have parts := parts_of_src sf
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
    | ord se np =>
      obtain ⟨row, holds, next⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      have uR : u.RIP.toNat = 0x400216 := by
        rw [Control.activeContext selU.1 selU.2] at shown
        cases Option.some.inj shown
        rw [show u.RIP = (ThreadContext.capture u).RIP from rfl, rip]
        rfl
      have avoid := List.all_eq_true.mp flows_avoid_400216
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv parts active mem holds next
        have frow := selected_top_frame_flow inv parts (past_of_src sf) active reached cs
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        have a := avoid _ frow
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip, contEq] at uR
        exact a.2 uR
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) = .call t.toNat (s.RIP.toNat + n) := by
          rcases shape with rfl | rfl <;> rfl
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip] at uR
        exact a.1 uR
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := rowFn_of_mem mem
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) parts.stack.toSS active next ok.2
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step parts.stack.toSS active next (rowFn_of_mem mem)
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
  · rcases live_gate_arrival live step ⟨ctx, shown, rip⟩ (by decide) (by decide) with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, active.1, active.2] at quiet
    · have c := List.all_eq_true.mp crypto_avoid_400216 _ call.call
      simp at c

/-- A step from a state hiding PID 1's context to one showing it at `target` completes PID 1's
saved call, whose return point is `target`. -/
private theorem hidden_install {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (shown : parentAt e.after target) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = target := by
  obtain ⟨ctx, shownCtx, rip⟩ := shown
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : ThreadContext}, Coverage.Source e.before held →
      ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
        held.RIP = entry.returnPoint.rip := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · exact ⟨task, entry, found, carries, rfl⟩
  have frame := peerContextFrame inv mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shownCtx
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : ThreadContext.capture e.after = ctx := Option.some.inj (live.symm.trans shownCtx)
        obtain ⟨held, source, rip', _⟩ := frame.live ⟨current, user⟩
        obtain ⟨t, en, found, carries, r⟩ := measured source
        exact ⟨t, en, found, carries, r.symm.trans (rip'.symm.trans rip)⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shownCtx
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shownCtx
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev _ was same).elim
        · exact ⟨prev, entry, was, carries, rip⟩
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shownCtx

/-- PID 1 selected at the fork wrapper's RET `0x400216`: the last arrival there is the reply to
its pending fork, and every later edge keeps PID 1's visible context. -/
theorem fork_reply_before_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s)
    (pc : s.RIP = 0x400216) :
    ∃ pre p answers resumed es middle, h = (pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle ∧
      (∃ call : KernelData.PendingSyscall p.external pid1, p.external.pendingSyscall? pid1 = some call ∧
        Engine.syscallNumber call.entry.context = 57) ∧
      ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before := by
  have pos : parentAt s 0x400216 := ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  obtain ⟨pre, e, idle, cursor, split, src, step, arrived, changed, quiet, _⟩ :=
    last_arrival inv (by decide) pos
  have sfE : SourceFacts pre e.before := src_prefix sf split
  have mi : MachineInv e.before := sfE.machine
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x mem
    obtain ⟨none_, ⟨ctx, shown, _⟩, _⟩ := quiet x mem
    obtain ⟨left, right, part⟩ := List.append_of_mem mem
    have whole : h = (pre ++ e :: left) ++ x :: right := by simp [split, part]
    obtain ⟨_, invX⟩ := inv_split inv whole
    have ran := Cleanup.reached_member_step inv.reached
      (show x ∈ h by rw [whole]; exact List.mem_append_right _ List.mem_cons_self)
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX (src_prefix sf whole).machine ran
      none_ shown, shown]
  cases who : parentInstruction e with
  | some q =>
    obtain ⟨i, dec, selE, _⟩ := parentInstruction_source who
    rw [dec] at step
    exact (own_not_400216_src src sfE selE step arrived).elim
  | none =>
    cases hid : Control.scrubContext e.before with
    | some ctx =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed src mi step who hid
      obtain ⟨c2, shown, rip⟩ := arrived
      rw [keep] at shown
      cases shown
      exact (changed ⟨who, _, hid, rip⟩).elim
    | none =>
      obtain ⟨task, entry, found, carries, ret⟩ := hidden_install src mi step hid arrived
      obtain ⟨pc0, ret0, regs, _, _⟩ :=
        Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) carries
      have pcEq : pc0 = 0x400214 := by
        have two : pc0 + 2 = 0x400216 := ret0.symm.trans ret
        have := congrArg (fun x : BitVec 64 => x - 2) two
        simp only [BitVec.add_sub_cancel] at this
        exact this.trans (by decide)
      have row0 := List.all_eq_true.mp fork_row _ regs.row
      rw [pcEq] at row0
      have row : (Engine.syscallNumber entry.context).toNat = 57 := by simpa using row0
      have nr : Engine.syscallNumber entry.context = 57 := BitVec.eq_of_toNat_eq row
      have pend : task.phase = .syscall entry := by
        rcases carries with p | ⟨wait, b⟩ | ⟨code, i⟩
        · exact p
        · exact absurd row (mi.pid1Ctx.blocked_number found b)
        · exact (mi.pid1Ctx.not_interrupted found i).elim
      have cur := forkEntry_current_src src sfE ⟨task, found, .inl pend⟩ nr
      by_cases isReply : ∃ answers, e.decision = .reply answers
      · obtain ⟨answers, dec⟩ := isReply
        obtain ⟨call, pending, _, same⟩ := pendingSyscall?_of cur found pend
        refine ⟨pre, e.before, answers, e.after, e.events, idle, ?_, ⟨call, pending, same ▸ nr⟩, peers⟩
        rw [split]
        cases e
        simp only at dec
        subst dec
        simp
      · obtain ⟨_, found', _⟩ :=
          pending_nonreply_frame cur found pend (fun a eq => isReply ⟨a, eq⟩) step
        obtain ⟨c, shownC, _⟩ := arrived
        simp [Control.scrubContext, found', pend, bind, Option.bind] at shownC

end Sub.Kept
end ProvableZdr.Gate.Proof
