import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
import ProvableZdr.Gate.Proof.Pid1Prov.ForkCaller
import ProvableZdr.Gate.Contracts.Launch.BeforeFork

/-! The step of the child-slot invariant across one PID-1 instruction. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86.UserProcess CallSetup Census Census.Prov

def WaitBlockedSrc (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Src h s → WaitBlockedAt s

/-- The routed premises of the child-slot invariant. -/
structure Routed (Src : List Edge → KernelState → Prop) : Prop where
  slot : ChildSlotStep Src
  boot : BootSlotClear Src
  armed : ForkArmed Src
  exact : Pid1WaitExactResult Src
  blocked : Pid1WaitBlockedKept
  pending : Pid1PendingCurrent

/-- The wait rule may read the source predicate carried through the slot induction. -/
structure RoutedSrc (Src : List Edge → KernelState → Prop) : Prop where
  slot : ChildSlotStep Src
  boot : BootSlotClear Src
  armed : ForkArmed Src
  exact : Pid1WaitExactResult Src
  blocked : WaitBlockedSrc Src
  pending : Pid1PendingCurrent

theorem Routed.withSource {Src} (r : Routed Src) : RoutedSrc Src := by
  refine ⟨r.slot, r.boot, r.armed, r.exact, ?_, r.pending⟩
  intro h s w inv src d u es task entry wait step found phase nr other
  exact r.blocked inv step found phase nr other

/-! ### Tools -/

/-- An outstanding child is an attempt's child: its PID is in range. -/
theorem bounds_of_inv {h s w} (inv : Invariant installed h s w) : Bounds h := by
  intro tid out
  have eq := Launch.outstandingChild_eq_active installed h inv.endpoint.monitor
  rw [out] at eq
  unfold Launch.activeChild at eq
  cases act : (monAt installed h).active with
  | none => simp [act] at eq
  | some i =>
    cases att : (monAt installed h).attempts[i]? with
    | none => simp [act, att] at eq
    | some q =>
      simp only [act, att, Option.bind_some] at eq
      split at eq
      · cases eq
      · have kids := (inv.endpoint.refined.attempts.processes i q att).child tid eq.symm
        exact ⟨kids.1, kids.2.1⟩

theorem slot_keep_src {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} (b : Hist Src (pre ++ [e]) e.after)
    (nw : ∀ i, e.decision = .run i → Control.selected e.before → e.before.RIP ∉ childSlotWriterPCs) :
    ∀ a, ChildSlotAddress a → Control.gateByte e.after a = Control.gateByte e.before a := by
  obtain ⟨b0, -, step⟩ := b.last
  obtain ⟨w, inv⟩ := b0.inv
  exact R.slot inv b0.src b0.past step nw

theorem plainPC_of {n : Nat} (sp : special n = false) : PlainPC n := by
  by_cases r : 0x400000 ≤ n ∧ n < 0x407000
  · exact PlainPC.of_special sp r.1 r.2
  · exact PlainPC.outside (by omega)

theorem selected_not_carries {s : KernelState} (on : Control.selected s) {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carry : Coverage.Carries task.phase entry) : False := by
  have user : task.phase.isUser = true := by simpa [found] using on.2
  rcases carry with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq,Task.Phase.isUser] at user

theorem pid1_syscall_user {s u : KernelState} (on : Control.selected s) (row : Pid1Phase.RunRow s u)
    {task : Task} {entry : SyscallEntry} (found : u.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) : False :=
  selected_not_carries on (row.task ▸ found) (.inl phase)

theorem runRow_not_syscall {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (row : Pid1Phase.RunRow s u) (site : s.RIP ∈ syscallPCs) (step : Engine.step P s (.run i) = .next u es) :
    False := by
  obtain ⟨t, _, rfl, _⟩ := Pid1Prov.measuredSyscall_pending inv on site step
  have look : (Syscall.pending s pid1 t i.bits).external.task? pid1 =
      some {t with phase := .syscall (Syscall.entryOf (attemptState s i.bits))} := by
    simp [Syscall.pending, Syscall.entryOf, LinuxUserProofs.task?_setTask]
  exact pid1_syscall_user on row look rfl

theorem pcOf (s : KernelState) : s.RIP = BitVec.ofNat 64 s.RIP.toNat := by simp

private theorem syscall_small : ∀ p ∈ syscallPCs.map BitVec.toNat, p < 0x407000 := by decide +kernel

private theorem syscall_special : ∀ p ∈ syscallPCs.map BitVec.toNat, special p = true →
    p = 0x400214 ∨ p = 0x400270 ∨ p = 0x4003e6 ∨ p = 0x4000ae := by decide +kernel

private theorem syscall_keeps : ∀ p ∈ syscallPCs.map BitVec.toNat, gateKeepsFrames p = true := by decide +kernel

private theorem rows400214 : ∀ r ∈ Coverage.syscallRows, r.1 = 0x400214 → r.2 = 57 := by decide +kernel

theorem tail_facts {t : Nat} {tid : Tid} {ctx : Ctx} (tail : tailPC t = true) :
    deadPC t = false ∧ Facts t tid ctx := by
  simp only [tailPC, Bool.or_eq_true, beq_iff_eq] at tail
  rcases tail with ((rfl | rfl) | rfl) | rfl <;>
    exact ⟨rfl, facts_none rfl rfl rfl (by decide) (by decide)⟩

theorem ctxPos_tailAt {head s tid} {ctx : Ctx} {t : Nat} (pc : ctx.RIP.toNat = t) (tail : tailPC t = true) :
    CtxPos head s tid ctx :=
  ctxPos_tail t pc (tail_facts (tid := tid) (ctx := ctx) tail).1 tail (tail_facts tail).2

/-! ### PID-1 instructions -/

private theorem seed_of_pair {p t : Nat}
    (pair : [(0x400607, 0x40060e), (0x400614, 0x40061b), (0x400417, 0x40041a), (0x40385d, 0x403860),
      (0x403999, 0x40399c)].contains (p, t) = true) :
    p = 0x400607 ∨ p = 0x400614 ∨ p = 0x400417 ∨ p = 0x40385d ∨ p = 0x403999 := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq] at pair
  omega

/-- An ordinary PID-1 step from a plain PC onto a special PC enters a clause through a seed, enters
the tail, or enters the fork CALL or the boot slot clear, where no child is outstanding. -/
private theorem enter_special {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} {tid : Tid}
    {head : Option CallFrame} (b : Hist Src (pre ++ [e]) e.after) (on' : Control.selected e.after)
    (live : Live (pre ++ [e]) tid)
    (notSeed : ¬ (e.before.RIP.toNat = 0x400607 ∨ e.before.RIP.toNat = 0x400614 ∨
      e.before.RIP.toNat = 0x400417 ∨ e.before.RIP.toNat = 0x40385d ∨ e.before.RIP.toNat = 0x403999))
    (allowed : allowedEntry e.before.RIP.toNat e.after.RIP.toNat = true) :
    CtxPos head e.after tid (ThreadContext.capture e.after) := by
  obtain ⟨w', inv'⟩ := b.inv
  simp only [allowedEntry, Bool.or_eq_true, beq_iff_eq] at allowed
  rcases allowed with ((tail | fork) | boot) | pair
  · exact ctxPos_tailAt rfl tail
  · have none := ChildPremises.empty_at_fork_call inv' on' (BitVec.eq_of_toNat_eq fork)
    rw [live.1] at none; cases none
  · have none := R.boot inv' b.src b.past on' (BitVec.eq_of_toNat_eq boot)
    rw [live.1] at none; cases none
  · exact (notSeed (seed_of_pair pair)).elim

/-- The fork wrapper's RET lands on the fork CALL's continuation with the fork result. -/
private theorem fork_ret {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} {i : StepInputs} {tid : Tid}
    {head : Option CallFrame} (b : Hist Src (pre ++ [e]) e.after) (on : Control.selected e.before)
    (step : Engine.step P e.before (.run i) = .next e.after e.events)
    (pc : e.before.RIP.toNat = 0x400216)
    (P : CtxPos (callStack pre).head? e.before tid (ThreadContext.capture e.before)) :
    CtxPos head e.after tid (ThreadContext.capture e.after) := by
  obtain ⟨b0, -, -⟩ := b.last
  obtain ⟨w, inv0⟩ := b0.inv
  obtain ⟨_, lf, ss⟩ := b.archive pre e [] rfl
  have W : ForkWin 0x400216 tid (ThreadContext.capture e.before) e.before (callStack pre).head? :=
    pc ▸ P.fork (by change tailPC e.before.RIP.toNat = false; rw [pc]; rfl)
      (by change forkPC e.before.RIP.toNat = true; rw [pc]; rfl)
  obtain ⟨f, hf, floc⟩ := W.frame rfl
  have ret : Pid1Phase.RetSuccessor e.before := by
    refine ⟨by rw [pc]; decide, by rw [pc]; decide, ?_⟩
    rw [pc]; decide +kernel
  obtain ⟨rip, -, -⟩ := gate_ret_step inv0.endpoint.refined.machine on ret.1 ret.2.1 ret.2.2 step
  obtain ⟨f', tail, cs, urip, len⟩ := ret_frame inv0 lf ss on ret rip
  rw [cs] at hf
  cases Option.some.inj hf
  have flen : f.length = 5 := by
    rw [floc] at len
    exact Option.some.inj (len.symm.trans (by decide +kernel))
  have upc : (ThreadContext.capture e.after).RIP.toNat = 0x4037aa := by
    change e.after.RIP.toNat = _
    rw [urip, cont_toNat len, floc, flen]; rfl
  have m := inv0.endpoint.refined.machine
  have keep := slot_keep_src R b (fun i' _ _ mem => by
    rw [pcOf e.before, pc] at mem; exact absurd mem (by decide))
  refine ctxPos_fork 0x4037aa upc rfl rfl rfl ⟨?_, ?_, (keep _ (.inl rfl)).trans W.active,
    fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    (facts_none rfl rfl rfl (by decide) (by decide))
  · rw [capture_get, ret_keeps m on ret step .rax (by decide), ← capture_get]; exact W.rax
  · rw [capture_get, ret_keeps m on ret step .rbx (by decide), ← capture_get]; exact W.rbx

/-- A live position moves across a PID-1 instruction that stays in user mode. -/
theorem run_pos_src {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} {i : StepInputs} {tid : Tid}
    (b : Hist Src (pre ++ [e]) e.after) (earlier : Earlier pre)
    (d : e.decision = .run i) (on : Control.selected e.before) (row : Pid1Phase.RunRow e.before e.after)
    (live : Live (pre ++ [e]) tid)
    (P : CtxPos (callStack pre).head? e.before tid (ThreadContext.capture e.before)) :
    CtxPos (callStack (pre ++ [e])).head? e.after tid (ThreadContext.capture e.after) := by
  obtain ⟨b0, -, step⟩ := b.last
  rw [d] at step
  obtain ⟨w, inv0⟩ := b0.inv
  obtain ⟨w', inv'⟩ := b.inv
  have on' : Control.selected e.after := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have l0 := live_of_call_none (call_none_of_run d) live
  have bd := bounds_of_inv inv0 tid l0.1
  have keepOf : e.before.RIP.toNat ∉ writerNats →
      ∀ a, ChildSlotAddress a → Control.gateByte e.after a = Control.gateByte e.before a :=
    fun nw => slot_keep_src R b (fun _ _ _ m => nw (List.mem_map_of_mem m))
  have useAdv : Advances e.before.RIP.toNat →
      CtxPos (callStack (pre ++ [e])).head? e.after tid (ThreadContext.capture e.after) :=
    fun A => (A inv0 on (pcOf _) step bd.1 bd.2 inv'.endpoint.refined.machine P keepOf).2
  cases sp : special e.before.RIP.toNat
  · have pp := plainPC_of sp
    have M : Mem e.before tid := P.mem pp.tail pp.fork pp.lane
    have nw : e.before.RIP.toNat ∉ writerNats := fun m => by rw [writers_special _ m] at sp; cases sp
    have M' := M.keep (keepOf nw)
    by_cases seed : e.before.RIP.toNat = 0x400607 ∨ e.before.RIP.toNat = 0x400614 ∨
        e.before.RIP.toNat = 0x400417 ∨ e.before.RIP.toNat = 0x40385d ∨ e.before.RIP.toNat = 0x403999
    · exact useAdv (advances_seed seed)
    rcases inv0.endpoint.refined.machine.control on with gate | crypto
    · obtain ⟨k, mem, spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
      have hs := spec inv0 on rfl step
      cases k with
      | sys =>
        obtain ⟨task, entry, found, phase, _⟩ := hs
        exact (pid1_syscall_user on row found phase).elim
      | ord se np =>
        obtain ⟨_, _, np'⟩ := hs
        cases tsp : special e.after.RIP.toNat
        · exact ctxPos_plain (plainPC_of tsp) M'
        have entry : ∀ t ∈ stepTargets (.ord se np), e.after.RIP = t →
            CtxPos (callStack (pre ++ [e])).head? e.after tid (ThreadContext.capture e.after) := by
          intro t tm eq
          have allowed := egress mem sp tm (eq ▸ tsp)
          rw [← eq] at allowed
          exact enter_special R b on' live seed allowed
        cases np with
        | fall nxt => exact entry nxt (by simp [stepTargets]) np'.1
        | branch tgt fl =>
          rcases np'.2.2.2.2 with e1 | ⟨f, rfl, e1, _⟩
          · exact entry tgt (by simp [stepTargets]) e1
          · exact entry f (by simp [stepTargets]) e1
        | callDirect tgt => exact entry tgt (by simp [stepTargets]) np'.1
        | callIndirect tgt =>
          have pl := indirect_plain _ np'.2
          rw [← np'.1] at pl
          rw [pl] at tsp; cases tsp
        | rep fl =>
          rcases np'.2.2.2 with e1 | e1
          · rw [e1, sp] at tsp; cases tsp
          · exact entry fl (by simp [stepTargets]) e1
        | switch j =>
          obtain ⟨atPC, target⟩ := np'
          have bound := SwitchGuarded.bound b0.guarded on j atPC
          have pl := indirect_plain _ (target bound).2
          rw [pl] at tsp; cases tsp
        | ret =>
          obtain ⟨ret, rip⟩ := np'
          obtain ⟨_, lf, ss⟩ := b.archive pre e [] rfl
          exact ret_special b0 earlier lf ss d on step sp ret rip tsp live M'
    · obtain ⟨_, _, _, alt⟩ := LiveCryptoDF.liveCrypto_step_stack inv0 crypto on step
      rcases alt with ⟨_, out, _⟩ | ⟨_, _, _, _, r, _, call, _, _, _, urip, _, _, _, small, _⟩
      · exact ctxPos_plain (PlainPC.outside out) M'
      · have val : e.after.RIP.toNat = r := by rw [urip]; exact Nat.mod_eq_of_lt (by omega)
        have pl := crypto_plain _ call.call
        exact ctxPos_plain (plainPC_of (val ▸ pl)) M'
  · have alive : deadPC e.before.RIP.toNat = false := P.alive
    by_cases f216 : e.before.RIP.toNat = 0x400216
    · exact fork_ret R b on step f216 P
    have sysAt : ∀ q : Nat, e.before.RIP.toNat = q → BitVec.ofNat 64 q ∈ syscallPCs → False :=
      fun q eq mem => runRow_not_syscall inv0 on row (by rw [pcOf e.before, eq]; exact mem) step
    by_cases s270 : e.before.RIP.toNat = 0x400270
    · exact (sysAt _ s270 (by decide)).elim
    by_cases s0ae : e.before.RIP.toNat = 0x4000ae
    · exact (sysAt _ s0ae (by decide)).elim
    exact useAdv (advances_live sp alive f216 s270 s0ae)

/-- A PID-1 SYSCALL saves an entry that satisfies the invariant. -/
private theorem issue_entry {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} {i : StepInputs}
    (b : Hist Src (pre ++ [e]) e.after) (old : G pre e.before)
    (d : e.decision = .run i) (on : Control.selected e.before)
    {task : Task} {entry : SyscallEntry} (found : e.after.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (issued : Pid1Phase.Issued e.before entry) :
    ForkPend (pre ++ [e]) e.after ∧
      ∀ tid, Live (pre ++ [e]) tid → EntryPos e.after tid entry := by
  obtain ⟨b0, -, step⟩ := b.last
  rw [d] at step
  obtain ⟨w, inv0⟩ := b0.inv
  have site := issued.site
  have small := syscall_small _ (List.mem_map_of_mem site)
  have ret : entry.returnPoint.rip.toNat = e.before.RIP.toNat + 2 := by
    rw [issued.ret]
    change (e.before.RIP.toNat + 2) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have keep := slot_keep_src R b
  have cs : callStack (pre ++ [e]) = callStack pre := by
    rw [callStack_snoc, stackChange_of_keepPC (syscall_keeps _ (List.mem_map_of_mem site))]; rfl
  constructor
  · intro task' entry' found' carry' rp
    cases Option.some.inj (found'.symm.trans found)
    have same0 : entry' = entry := carries_unique carry' (.inl phase)
    rw [same0] at rp
    have pn : e.before.RIP.toNat = 0x400214 := by omega
    have pc : e.before.RIP = 0x400214 := BitVec.eq_of_toNat_eq pn
    obtain ⟨t, _, after, _⟩ := Pid1Prov.measuredSyscall_pending inv0 on site step
    have look : e.after.external.task? pid1 =
        some {t with phase := .syscall (Syscall.entryOf (attemptState e.before i.bits))} := by
      rw [after]; simp [Syscall.pending, Syscall.entryOf, LinuxUserProofs.task?_setTask]
    have same : entry = Syscall.entryOf (attemptState e.before i.bits) := by
      have := congrArg (Option.map Task.phase) (found.symm.trans look)
      simp [phase] at this; exact this
    have rbx : entry.context.get .rbx = e.before.regValue .rbx := by
      rw [same]
      exact (privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_reg) (by decide) (by decide)
    obtain ⟨base, _⟩ := Pid1Prov.forkFrame_of_table inv0 b0.prior (machines_of_archive b0.archive) on pc
    have mi' := b.mi
    obtain ⟨pc', rp', regs, rax, _⟩ := Coverage.MeasuredEntry.of_carries (mi'.pid1Ctx.2 task found) (.inl phase)
    have at' := returnPoint_site regs.site (b := 0x400214) (by decide) (by rw [← rp', issued.ret, pc]; rfl)
    have nr := rows400214 _ regs.row at'
    have rax57 : e.before.regValue .rax = 57 := by
      rw [← issued.rax, rax]
      apply BitVec.eq_of_toNat_eq
      exact nr
    have act := R.armed inv0 b0.src b0.past on pc rax57
    rw [same0]
    refine ⟨rbx.trans (BitVec.eq_of_toNat_eq (y := (0x44e040 : BitVec 64)) base), (keep (fun _ _ _ m => by rw [pc] at m; exact absurd m (by decide))
      _ (.inl rfl)).trans act, ?_⟩
    rw [cs]
    let wb := (0x400214, Wrappers.pre400214)
    obtain ⟨start, ⟨f, top, _, source, _, _⟩, _⟩ :=
      callerAtIssue (b := wb) (by decide +kernel) (by decide) inv0 b0.prior (machines_of_archive b0.archive) on
        (by rw [pc]; rfl)
    have single : gateDirectSources (wrapperEntryPC wb).toNat = [0x4037a5] := by decide +kernel
    exact ⟨f, top, BitVec.toNat_inj.mp (List.mem_singleton.mp (single ▸ source))⟩
  · intro tid live
    have l0 := live_of_call_none (call_none_of_run d) live
    have P := old.ctx tid l0 _ (Control.activeContext on.1 on.2)
    have alive : deadPC e.before.RIP.toNat = false := P.alive
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro eq
      rw [ret] at eq
      have : e.before.RIP.toNat = 0x400214 := by omega
      rw [this] at alive; cases alive
    · intro eq
      rw [ret] at eq
      have : e.before.RIP.toNat = 0x4003e6 := by omega
      rw [this] at alive; cases alive
    · intro eq
      rw [ret] at eq
      have at270 : e.before.RIP.toNat = 0x400270 := by omega
      have r := P.facts.rdi (by change rdiTid e.before.RIP.toNat = true; rw [at270]; rfl)
      change (Engine.syscallArguments entry.context).arg1 = _
      rw [issued.arguments]
      exact r
    · intro n272 n0b0
      rw [ret] at n272 n0b0
      have sp : special e.before.RIP.toNat = false := by
        cases c : special e.before.RIP.toNat
        · rfl
        · rcases syscall_special _ (List.mem_map_of_mem site) c with h | h | h | h <;> rw [h] at alive <;>
            first | omega | exact absurd alive (by decide)
      have pp := plainPC_of sp
      have nw : e.before.RIP.toNat ∉ writerNats := fun m => by rw [writers_special _ m] at sp; cases sp
      exact (P.mem pp.tail pp.fork pp.lane).keep (keep (fun _ _ _ m => nw (List.mem_map_of_mem m)))

/-- The child-slot invariant across one PID-1 instruction. -/
theorem own_step_src {Src} (R : RoutedSrc Src) {pre : List Edge} {e : Edge} {i : StepInputs}
    (b : Hist Src (pre ++ [e]) e.after) (old : G pre e.before) (earlier : Earlier pre)
    (d : e.decision = .run i) (on : Control.selected e.before) : G (pre ++ [e]) e.after := by
  obtain ⟨b0, -, step⟩ := b.last
  rw [d] at step
  obtain ⟨w, inv0⟩ := b0.inv
  obtain ⟨w', inv'⟩ := b.inv
  rcases pid1_run_row_or_syscall inv0 on step with row | ⟨task, entry, found, phase, issued⟩
  · have on' : Control.selected e.after := ⟨row.current.trans on.1, row.task ▸ on.2⟩
    refine ⟨bounds_of_inv inv', fun task entry found carry _ => (selected_not_carries on' found carry).elim,
      ?_, fun tid _ task entry found carry => (selected_not_carries on' found carry).elim⟩
    intro tid live ctx v
    cases Option.some.inj ((Control.activeContext on'.1 on'.2).symm.trans v)
    have l0 := live_of_call_none (call_none_of_run d) live
    exact run_pos_src R b earlier d on row live (old.ctx tid l0 _ (Control.activeContext on.1 on.2))
  · obtain ⟨pend, pos⟩ := issue_entry R b old d on found phase issued
    refine ⟨bounds_of_inv inv', pend, fun tid _ ctx v => (scrub_not_carries v found (.inl phase)).elim, ?_⟩
    intro tid live task' entry' found' carry'
    cases Option.some.inj (found'.symm.trans found)
    obtain rfl := carries_unique carry' (.inl phase)
    exact pos tid live

end ProvableZdr.Gate.Proof.Sub.MTruncate
