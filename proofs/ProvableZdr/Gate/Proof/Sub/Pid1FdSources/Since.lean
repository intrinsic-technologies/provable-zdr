import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger
import ProvableZdr.Gate.Proof.Machine.ReplyDescriptors

/-! # The ledger along a kept row

`ledger_stays`: if since an earlier history `g` PID 1 has stayed on spans `L` (its contexts at the
source of every later edge, and at the end, lie on `L` while in the measured text) and no
descriptor SYSCALL `X` has both `X` and its return `X + 2` on `L` (`fdSafe L`), then PID 1's
ledger is the one of `g`.

A reply that changes the ledger completes a call PID 1 carried at its source, issued at a
descriptor SYSCALL `X` (`fdReply_facts`), so `X` is on `L` there. After it PID 1 carries no call,
so any later context of PID 1 comes, through `Census.NonPid1Frame`, from `entry.complete v` at
`X + 2`: the first context after the reply is at `X + 2`, and it is on `L` too. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Kept

/-! ## Descriptor SYSCALLs -/

/-- The SYSCALL PCs of PID 1's `open`, `close`, `socket` and `pipe2` rows. -/
def fdSyscalls : List Nat :=
  [0x400115, 0x400232, 0x400386, 0x4003a6, 0x4003c6, 0x4003e6, 0x4001da]

theorem fd_rows : Coverage.syscallRows.all (fun r =>
    !(r.2 == 2 || r.2 == 3 || r.2 == 41 || r.2 == 293) || fdSyscalls.contains r.1) = true := by
  decide +kernel

theorem fd_reached : fdSyscalls.all (fun x =>
    ReleasePC.reached x && ReleasePC.reached (x + 2)) = true := by
  decide +kernel

theorem fd_row {pc nr : Nat} (row : (pc, nr) ∈ Coverage.syscallRows) (listed : nr ∈ [2, 3, 41, 293]) :
    pc ∈ fdSyscalls := by
  have one := List.all_eq_true.mp fd_rows _ row
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl <;> simpa using one

/-- No descriptor SYSCALL has both itself and its return position on the spans. -/
def fdSafe (L : List Span) : Bool :=
  fdSyscalls.all fun x => !(L.any fun p => p.has x) || !(L.any fun p => p.has (x + 2))

theorem fdSafe_not_both {L : List Span} (safe : fdSafe L = true) {x : Nat} (mem : x ∈ fdSyscalls)
    {p q : Span} (pm : p ∈ L) (qm : q ∈ L) (px : p.has x = true) (qx : q.has (x + 2) = true) :
    False := by
  have one := List.all_eq_true.mp safe x mem
  have a : (L.any fun p => p.has x) = true := List.any_eq_true.mpr ⟨p, pm, px⟩
  have b : (L.any fun p => p.has (x + 2)) = true := List.any_eq_true.mpr ⟨q, qm, qx⟩
  simp [a, b] at one

/-! ## A descriptor reply -/

/-- After a returning outcome PID 1 carries no call. -/
theorem no_carries_after_return {s u es v} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns v) (done : Engine.completeSyscall P s pid1 r = .next u es)
    {t entry} (found : u.external.task? pid1 = some t) (carried : Coverage.Carries t.phase entry) :
    False := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
  split at done <;> try contradiction
  -- `completeSyscall`: a returned restart code is one of two gaps.
  split at done
  · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at done
  | some c =>
    simp only [pending] at done
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c (Engine.returnFromSyscall c.entry v)
    obtain ⟨prev, was, kept⟩ := (Coverage.Kept.default_delivery live done).saved t found
    change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some prev at was
    rw [task?_setTask] at was
    simp only [ite_true, Option.some.injEq] at was
    subst prev
    rcases carried.of_kept kept with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- A reply that changes the ledger: PID 1 carried the call at the source, issued at a
descriptor SYSCALL `pc` and returning to `pc + 2`; after the reply PID 1 carries no call. -/
theorem fdReply_facts {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (fd : fdReply ⟨s, d, u, es⟩ = some c) :
    (∃ answers, d = .reply answers) ∧
    ∃ task entry, s.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat ∈ fdSyscalls ∧
      (∀ v, (entry.complete v).RIP.toNat = (Pid1Prov.savedIssueContext entry).RIP.toNat + 2) ∧
      ∀ t e, u.external.task? pid1 = some t → ¬ Coverage.Carries t.phase e := by
  cases d with
  | run _ | schedule _ | resume _ _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ =>
    simp [fdReply] at fd
  | reply answers =>
  refine ⟨⟨answers, rfl⟩, ?_⟩
  simp only [fdReply] at fd
  split at fd
  · rename_i cur
    obtain ⟨call, pending, listed⟩ := Option.bind_eq_some_iff.mp fd
    split at listed
    · rename_i member
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      have carries : Coverage.Carries call.task.phase call.entry := .inl phase
      obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
      have issue : (Pid1Prov.savedIssueContext call.entry).RIP = pc := by
        change call.entry.returnPoint.rip - (2 : BitVec 64) = pc
        rw [rip]
        exact BitVec.add_sub_cancel _ _
      have small : pc.toNat < 0x400400 := by
        have := fd_row regs.row member
        simp only [fdSyscalls, List.mem_cons, List.not_mem_nil, or_false] at this
        omega
      refine ⟨call.task, call.entry, found, carries, ?_, ?_, ?_⟩
      · rw [issue]
        exact fd_row regs.row member
      · intro v
        rw [Census.syscallComplete_rip, rip, issue]
        exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      · intro t e after carried
        rcases Coverage.reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨tid, current, branches⟩
        · rw [cur] at idle
          cases idle
        · obtain rfl : pid1 = tid := Option.some.inj (cur.symm.trans current)
          rcases branches with ⟨call', r, pending', ran, done⟩ | ⟨task, work, r, f0, ph0, _, _⟩ |
            ⟨task, _, f0, ph0, _, _⟩ | ⟨task, ctx0, addr0, result0, f0, ph0, _, _⟩
          · obtain rfl : call = call' := Option.some.inj (pending.symm.trans pending')
            obtain ⟨handled, _⟩ := ChildCases.handlerKept inv mi pending ran
            have returns : ∃ v, r.outcome = .returns v := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with nr | nr | nr | nr
              · rw [BitVec.eq_of_toNat_eq (y := (2 : BitVec 64)) nr] at ran
                exact (ProcOpen.open_dispatch_frames ran).2
              · rw [BitVec.eq_of_toNat_eq (y := (3 : BitVec 64)) nr] at ran
                exact (ProcOpen.close_dispatch_frames mi.sockets ran).2
              · have args := regs.socket nr
                rw [BitVec.eq_of_toNat_eq (y := (41 : BitVec 64)) nr] at ran
                exact (SetterFrame.SocketCreate.dispatch args.1 args.2.1 args.2.2 ran).2
              · rw [BitVec.eq_of_toNat_eq (y := (293 : BitVec 64)) nr] at ran
                exact (SetterFrame.PipeCreate.dispatch ran).2
            obtain ⟨v, out⟩ := returns
            exact no_carries_after_return handled.2.1 out done after carried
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

/-! ## PID 1's contexts across an edge -/

/-- A context of PID 1 after an edge has one before it: an instruction of PID 1 starts from its
selected context, and every other edge keeps its contexts or completes a carried call. -/
theorem here_back {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) {ctx : ThreadContext} (here : Here u ctx) :
    ∃ c, Here s c := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨_, _, sel⟩ := own
    exact ⟨_, here_capture sel⟩
  · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step
      (fun i hd sel => own ⟨i, hd, sel⟩)
    rcases here with shown | ⟨task, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨old, entry, v, was, carries, rfl⟩
      · exact ⟨ctx, .inl prev⟩
      · exact ⟨_, .inr ⟨old, entry, was, carries, rfl⟩⟩
    · obtain ⟨old, was, c⟩ := frame.carries task entry found carries
      exact ⟨_, .inr ⟨old, entry, was, c, rfl⟩⟩

/-- At a state, PID 1's contexts in the measured text lie on the spans. -/
def StaysOn (L : List Span) (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ L, onSpan h ctx p

/-- A descriptor reply leaves PID 1 off spans that hold its SYSCALL but not its return. -/
theorem fdReply_off {L : List Span} (safe : fdSafe L = true) {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (fd : fdReply ⟨s, d, u, es⟩ = some c)
    (before : StaysOn L h s) (after : StaysOn L (h ++ [⟨s, d, u, es⟩]) u)
    {ctx : ThreadContext} (here : Here u ctx) : False := by
  obtain ⟨⟨answers, rfl⟩, task, entry, found, carries, site, back, clear⟩ :=
    fdReply_facts inv mi step fd
  have reached := List.all_eq_true.mp fd_reached _ site
  simp only [Bool.and_eq_true] at reached
  obtain ⟨p, pm, pon⟩ := before _ (.inr ⟨task, entry, found, carries, rfl⟩) reached.1
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step
    (fun i hd => by cases hd)
  rcases here with shown | ⟨t, e, at_, c', rfl⟩
  · rcases frame.visible ctx shown with prev | ⟨old, entry', v, was, carries', rfl⟩
    · exact not_carries_of_shown prev found carries
    · obtain rfl := Option.some.inj (was.symm.trans found)
      obtain rfl := carries_inj carries' carries
      have r2 : ReleasePC.reached (entry'.complete v).RIP.toNat = true := by
        rw [back v]
        exact reached.2
      obtain ⟨q, qm, qon⟩ := after _ (.inl shown) r2
      have qx := has_of_on qon
      rw [back v] at qx
      exact fdSafe_not_both safe site pm qm (has_of_on pon) qx
  · exact clear t e at_ c'

/-! ## The ledger since `g` -/

/-- PID 1's ledger is unchanged since `g` while PID 1 stays on spans with no descriptor SYSCALL
together with its return. -/
theorem ledger_stays {L : List Span} (safe : fdSafe L = true) (g : List Edge) : ∀ n {h s w},
    h.length ≤ n → Invariant installed h s w →
    (∀ {pre x tail}, h = pre ++ x :: tail → MachineInv x.before) →
    ∀ rest, h = g ++ rest →
    (∀ pre x post, rest = pre ++ x :: post → StaysOn L (g ++ pre) x.before) →
    StaysOn L h s → (∃ ctx, Here s ctx) →
    pid1FdLedger h = pid1FdLedger g := by
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ rest split _ _ _
    have : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm
    rfl
  | succ n ih =>
    intro h s w len inv mis rest split stays last here
    rcases nil_or_snoc rest with rfl | ⟨pre, x, rfl⟩
    · rw [split, List.append_nil]
    cases hreach : inv.reached with
    | boot _ loaded =>
      simp at split
    | @snoc hist src d _ es _ step =>
      have eqs := List.append_inj' (s₁ := hist) (t₁ := [⟨src, d, s, es⟩]) (s₂ := g ++ pre)
        (t₂ := [x]) (by rw [← List.append_assoc] at split; exact split) rfl
      obtain ⟨rfl, hx⟩ := eqs
      obtain rfl := (List.singleton_inj.mp hx).symm
      have short : (g ++ pre).length ≤ n := by simp at len ⊢; omega
      obtain ⟨v, arch⟩ := inv.prefix (g ++ pre).length ⟨src, d, s, es⟩ (by simp)
      have prior : Invariant installed (g ++ pre) src v := by simpa only [List.take_left] using arch
      have mi : MachineInv src := mis (pre := g ++ pre) (tail := []) rfl
      have before : StaysOn L (g ++ pre) src := stays pre _ [] rfl
      obtain ⟨c0, here0⟩ := here
      have hereSrc := here_back prior mi step here0
      have past : ∀ {pre' x' tail'}, g ++ pre = pre' ++ x' :: tail' → MachineInv x'.before :=
        fun {pre' x' tail'} sp => mis (pre := pre') (x := x') (tail := tail' ++ [⟨src, d, s, es⟩])
          (by rw [sp]; simp)
      have staysPre : ∀ pre' x' post', pre = pre' ++ x' :: post' →
          StaysOn L (g ++ pre') x'.before :=
        fun pre' x' post' sp => stays pre' x' (post' ++ [⟨src, d, s, es⟩]) (by rw [sp]; simp)
      have old := ih short prior past pre rfl staysPre before hereSrc
      cases fd : fdReply ⟨src, d, s, es⟩ with
      | none =>
        rw [pid1FdLedger_snoc_other fd, old]
      | some c =>
        exact (fdReply_off safe prior mi step fd before last here0).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
