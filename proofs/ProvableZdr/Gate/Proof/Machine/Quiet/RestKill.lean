import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.Cut.PeerMonitor
import ProvableZdr.Gate.Proof.Machine.Cut.IdleCarry
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock

/-! # `KillCut` across a quiet idle edge

The `kill` field of `Refinement` at the successor of a quiet edge that is not an instruction of
PID 1 (`parentInstruction e = none`). The three clauses of `KillCut` name the kill target of the
active attempt (`ActiveKillTarget`) when PID 1 is selected at a kill CALL or at the kill `SYSCALL`,
and when its pending or blocked call is a kill.

* PID 1 selected after the edge at a kill PC. A kill PC is no `SYSCALL` return, so the context was
  already PID 1's visible context before the edge (`Cut.idle_visible_before`), and it has been since
  PID 1's last instruction, which left PID 1 selected there with the source `KillCut`
  (`Cut.carry_visible`, `killCtx_visible`).
* A pending or blocked kill after the edge was pending or blocked before it with the same entry
  (`peerContextFrame`), where the source `KillCut` names the target.

The target is then carried over each idle edge (`target_kept`). The monitor keeps the session,
the active index and the attempts: the edge is quiet, or it is a silent edge whose call is not
PID 1's (`observe_peer_frame`). The target's `signalGroup?` and parent follow from the process
facts of the successor once its process row is still there. That row is the one fact that is not
proved here: `KillTargetRowKept`. -/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Attempt

/-- A process row other than PID 1's survives an edge that is no instruction of
PID 1 and does not complete a `wait4` of PID 1. Why true: a row leaves the table only when its
parent reaps it. Every row's parent is PID 1 (`ChildParents`), which reaps only in `wait4`, and
PID 1's SIGCHLD disposition is the default, so an exiting child stays a zombie. -/
def KillTargetRowKept : Prop :=
  ∀ {h s w d u es} {tid : Tid}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es → CallSetup.parentInstruction ⟨s,d,u,es⟩ = none →
    (∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61) →
    tid ≠ pid1 → (s.external.process? tid.toProcessId).isSome →
    (u.external.process? tid.toProcessId).isSome

/-! ## The kill PCs -/

/-- The program counter is a kill CALL or the kill `SYSCALL`. -/
def KillPc (rip : BitVec 64) : Bool :=
  ReleasePC.killCalls.contains rip.toNat || rip.toNat == ReleasePC.killSyscall

theorem killPc_away : ∀ p ∈ syscallPCs, KillPc (BitVec.add p 2) = false := by
  simp only [syscallPCs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

/-- No `SYSCALL` return of the gate is a kill CALL or the kill `SYSCALL`. -/
theorem return_off_kill (p : BitVec 64) (listed : p ∈ syscallPCs) :
    (BitVec.add p 2).toNat ∉ ReleasePC.killCalls ∧ (BitVec.add p 2).toNat ≠ ReleasePC.killSyscall := by
  have off := killPc_away p listed
  simp only [KillPc, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at off
  exact off

/-! ## The monitor across a silent edge of another task -/

/-- The session, the active index and the attempts of `b` are those of `a`. -/
def SameAttempts (a b : Monitor) : Prop :=
  b.session = a.session ∧ b.active = a.active ∧ b.attempts = a.attempts

/-- A block that starts with a loop over no element is the rest of the block. -/
theorem bind_forIn_nil {P Q : Monitor → Prop} {α : Type} (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : P init)
    (hk : ∀ b, P b → Q (k b)) : Q (bind (forIn ([] : List α) init body) k) := hk _ h0

open Contracts.Attempt Receive in
set_option maxHeartbeats 4000000 in
/-- An edge with no vsock output whose call (if any) is not PID 1's changes only the monitor's
validity (`Cut.observe_peer_session` for the session alone). -/
theorem observe_peer_frame {a : Monitor} {e : Edge}
    (peer : ∀ c, e.call = some c → c.tid ≠ pid1)
    (silent : e.events.filterMap installed.vsock.output = []) :
    SameAttempts a (observe installed a e) := by
  have ns := Cut.nsm_replies_peer peer
  have split : installed.nsm.observe e = ((installed.nsm.observe e).1, []) := by
    rw [← ns]
  unfold ProvableZdr.Spec.Gate.observe
  rw [split, silent]
  unfold Id.run
  repeat inv_have_step
  refine bind_forIn_nil (P := SameAttempts a) _ _ _ ⟨rfl, rfl, rfl⟩ ?_
  intro b hb
  dsimp only
  simp only [List.forIn_nil]
  repeat' (first
    | inv_have_step
    | inv_ite_step
    | inv_pure_step
    | (rw [pure_bind])
    | (intro)
    | (split))
  all_goals first
    | exact hb
    | (simp only [SameAttempts] at hb ⊢; exact hb)
    | (exfalso; apply peer _ ‹e.call = some _›; simpa using ‹¬(_ != pid1) = true›)

/-- The monitor after a silent edge of another task. -/
theorem monAt_peer_frame {g : List Edge} {x : Edge} (peer : ∀ c, x.call = some c → c.tid ≠ pid1)
    (silent : x.events.filterMap installed.vsock.output = []) :
    SameAttempts (monAt installed g) (monAt installed (g ++ [x])) := by
  obtain ⟨session, active, attempts⟩ := observe_peer_frame (a := monAt installed g) peer silent
  rw [monAt_snoc]
  exact ⟨session, active, attempts⟩

/-! ## The kill target across one edge -/

/-- The kill target of the active attempt across an edge that keeps the monitor's attempts and
the process rows: the successor's process facts give its `signalGroup?` and its parent. -/
theorem target_kept {g g' : List Edge} {s u : KernelState} {arg : BitVec 64}
    (same : SameAttempts (monAt installed g) (monAt installed g')) (mi : MachineInv u)
    (rows : ∀ tid : Tid, tid ≠ pid1 → (s.external.process? tid.toProcessId).isSome →
      (u.external.process? tid.toProcessId).isSome)
    (old : ActiveKillTarget installed g s arg) : ActiveKillTarget installed g' u arg := by
  obtain ⟨session, active, attempts⟩ := same
  obtain ⟨i, q, tid, act, att, eligible, child, low, high, argEq, _, p, row, _⟩ := old
  obtain ⟨_, facts⟩ := mi.procs
  have other : tid ≠ pid1 := by
    rintro rfl
    exact absurd low (by decide)
  obtain ⟨p', row'⟩ := Option.isSome_iff_exists.mp (rows tid other (by rw [row]; rfl))
  have group : tid.toProcessId ≠ .namespaceInit := by
    intro eq
    have val := congrArg ProcessId.val eq
    simp only [Tid.toProcessId, ProcessId.namespaceInit] at val
    omega
  refine ⟨i, q, tid, active.trans act, by rw [attempts]; exact att, by rw [session]; exact eligible,
    child, low, high, argEq, ?_, p', row', facts.parents _ _ row' group⟩
  cases found : u.external.task? tid with
  | none =>
    have member : u.external.processes.contains tid.toProcessId = true :=
      Std.TreeMap.contains_iff_mem.mpr
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row'))
    simp [KernelData.signalGroup?, found, member]
  | some task => simp [KernelData.signalGroup?, found, facts.leaders tid task found]

/-! ## The kill target of a visible context -/

/-- The kill clauses of `KillCut` for a user context of PID 1. -/
def KillCtx (g : List Edge) (t : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ ReleasePC.killCalls → ActiveKillTarget installed g t (ctx.get .rdi)) ∧
  (ctx.RIP.toNat = ReleasePC.killSyscall →
    ActiveKillTarget installed g t (ctx.get .rdi) ∧ ctx.get .rsi = 9)

theorem killCtx_selected {g t w} (inv : Invariant installed g t w) (sel : Control.selected t) :
    KillCtx g t (Machine.ThreadContext.capture t) :=
  ⟨fun site => inv.endpoint.refined.kill.call sel site,
    fun site => inv.endpoint.refined.kill.syscall sel site⟩

/-- A visible context of a PID 1 in its user phase is its live context. -/
theorem selected_of_user {t : KernelState} {ctx task}
    (shown : Control.scrubContext t = some ctx) (found : t.external.task? pid1 = some task)
    (user : task.phase = .user) : Control.selected t := by
  have cur : t.external.current = some pid1 := by
    by_cases c : t.external.current = some pid1
    · exact c
    simp [Control.scrubContext, found, user, c, guard, bind, Option.bind, failure] at shown
  exact ⟨cur, by simp [found, user, Task.Phase.isUser]⟩

/-- A visible context of PID 1 that is not a `SYSCALL` return has the kill target of the active
attempt at a kill PC: PID 1's last instruction left it selected there, and every edge since was
idle from that visible context. -/
theorem killCtx_visible (rows : KillTargetRowKept) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (away : ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2)
    (shown : Control.scrubContext s = some ctx) : KillCtx h s ctx := by
  refine Cut.carry_visible
    (Q := fun g t => ∀ w', Invariant installed g t w' → SourceFacts g t → KillCtx g t ctx)
    away ?_ ?_ inv src.prefixMachine src.machine shown w inv src
  · intro g t w' inv' _ sc start _ _ _
    obtain ⟨task, found, phase⟩ := Cut.scrub_phase sc
    have sel : Control.selected t := by
      rcases start with rfl | ⟨g', x, rfl, after, pi⟩
      · obtain ⟨b, _, loaded⟩ := Cut.reached_nil inv'.reached
        obtain ⟨_, boot, lookup, user⟩ := boot_pid1_process loaded
        obtain rfl := Option.some.inj (found.symm.trans lookup)
        exact selected_of_user sc found user
      · obtain ⟨step, _⟩ := Cut.reached_snoc inv'.reached
        subst after
        obtain ⟨w0, invb⟩ := inv'.prefix g'.length x (by simp)
        rw [List.take_left' rfl] at invb
        obtain ⟨pc, record⟩ := Option.ne_none_iff_exists'.mp pi
        obtain ⟨i, run, selB, _⟩ := parentInstruction_source record
        rw [run] at step
        have user : task.phase = .user := by
          rcases Census.run_pid1_direct invb selB step task found with
            user | ⟨_, pending, _⟩ | ⟨_, trapped⟩ | ⟨_, exiting⟩
          · exact user
          · rcases phase with p | p <;> rw [p] at pending <;> cases pending
          · rcases phase with p | p <;> rw [p] at trapped <;> cases trapped
          · rcases phase with p | p <;> rw [p] at exiting <;> cases exiting
        exact selected_of_user sc found user
    rw [Cut.selected_capture sel sc]
    exact killCtx_selected inv' sel
  · intro g x w' invb mib step idle sc old w'' inva srca
    have srcb : SourceFacts g x.before := QuietPid1.source_split srca (tail := []) rfl
    have kill := old w' invb srcb
    have peer := Cut.visible_peer sc
    have silent := Cut.idle_silent invb inva (srcb.extra.prefixData srcb.machine) step idle sc
    have keep : ∀ arg, ActiveKillTarget installed g x.before arg →
        ActiveKillTarget installed (g ++ [x]) x.after arg :=
      fun arg => target_kept (monAt_peer_frame peer silent) srca.machine
        (fun tid other present => rows invb mib step idle
          (fun c call who => (peer c call who).elim) other present)
    exact ⟨fun site => keep _ (kill.1 site),
      fun site => ⟨keep _ (kill.2 site).1, (kill.2 site).2⟩⟩

/-! ## The edge -/

/-- A call of PID 1 that an edge reports is its pending or its blocked call. -/
theorem pid1_call_number {e : Edge} {c : Call} {t entry} (call : e.call = some c)
    (who : c.tid = pid1) (found : e.before.external.task? pid1 = some t)
    (phase : t.phase = .syscall entry ∨ ∃ reason, t.phase = .blocked entry reason) :
    c.nr = (Engine.syscallNumber entry.context).toNat := by
  obtain ⟨tid, cnr, args, cres⟩ := c
  change tid = pid1 at who
  subst who
  rcases call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · obtain ⟨ref, _, number, _, _⟩ := call_reply dec call
    obtain ⟨_, lookup, pending⟩ := pendingSyscall_lookup ref
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    rcases phase with p | ⟨_, p⟩
    · rw [p] at pending
      cases pending
      exact number
    · rw [p] at pending
      cases pending
  · obtain ⟨_, task, entry', wait, lookup, blocked, number, _, _⟩ := call_resume dec call
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    rcases phase with p | ⟨_, p⟩
    · rw [p] at blocked
      cases blocked
    · rw [p] at blocked
      cases blocked
      exact number

/-- The context frame of an edge that is no instruction of PID 1. -/
theorem idle_frame {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (idle : parentInstruction ⟨s,d,u,es⟩ = none) :
    Coverage.CtxFrame s u := by
  refine peerContextFrame (e := ⟨s,d,u,es⟩) inv mi step ?_
  intro i run selected
  have run' : d = .run i := run
  subst run'
  have sel : Control.selected s := selected
  have pc : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
    simp [parentInstruction, sel.1, sel.2]
  rw [idle] at pc
  cases pc

/-- `KillCut` at the successor of a quiet edge that is no instruction of PID 1. -/
theorem kill_idle (rows : KillTargetRowKept) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (idle : parentInstruction ⟨s,d,u,es⟩ = none) :
    KillCut installed (h ++ [⟨s,d,u,es⟩]) u := by
  have mi := src.machine
  have mon := quiet.2.2.2.2
  have same : SameAttempts (monAt installed h) (monAt installed (h ++ [⟨s,d,u,es⟩])) := by
    rw [mon]
    exact ⟨rfl, rfl, rfl⟩
  have keep : ∀ arg, (∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61) →
      ActiveKillTarget installed h s arg →
      ActiveKillTarget installed (h ++ [⟨s,d,u,es⟩]) u arg :=
    fun arg calls old => target_kept same target
      (fun tid other present => rows inv mi step idle calls other present) old
  have visible : gateUser u →
      (u.RIP.toNat ∈ ReleasePC.killCalls ∨ u.RIP.toNat = ReleasePC.killSyscall) →
      KillCtx h s (Machine.ThreadContext.capture u) ∧
        ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61 := by
    intro user site
    have shownU := Control.activeContext user.1 user.2
    have away : ∀ p ∈ syscallPCs, (Machine.ThreadContext.capture u).RIP ≠ BitVec.add p 2 := by
      intro p listed eq
      have off := return_off_kill p listed
      rw [← eq] at off
      rcases site with hit | hit
      · exact off.1 hit
      · exact off.2 hit
    have shownS := Cut.idle_visible_before inv mi step idle away shownU
    exact ⟨killCtx_visible rows inv src away shownS,
      fun c call who => (Cut.visible_peer (e := ⟨s,d,u,es⟩) shownS c call who).elim⟩
  refine ⟨fun user site => ?_, fun user site => ?_, ?_⟩
  · obtain ⟨old, calls⟩ := visible user (.inl site)
    exact keep _ calls (old.1 site)
  · obtain ⟨old, calls⟩ := visible user (.inr site)
    exact ⟨keep _ calls (old.2 site).1, (old.2 site).2⟩
  · intro t entry found phase nr
    obtain ⟨old, was, kept | ⟨_, parked⟩⟩ := (idle_frame inv mi step idle).task t found
    · have before : old.phase = .syscall entry ∨ ∃ reason, old.phase = .blocked entry reason := by
        rcases phase with pending | ⟨reason, blocked⟩
        · rw [pending] at kept
          exact kept
        · rw [blocked] at kept
          rcases kept with waits | ⟨pending, _⟩
          · exact .inr waits
          · exact .inl pending
      obtain ⟨aimed, signal⟩ := inv.endpoint.refined.kill.pending old entry was before nr
      refine ⟨keep _ ?_ aimed, signal⟩
      intro c call who
      have number := pid1_call_number (e := ⟨s,d,u,es⟩) call who was before
      omega
    · rcases phase with pending | ⟨reason, blocked⟩
      · rw [pending] at parked
        cases parked
      · rw [blocked] at parked
        cases parked

/-- The `kill` field of the successor from the leaf's clause, which covers an instruction of
PID 1. -/
theorem kill_of_residue (rows : KillTargetRowKept) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (rest : parentInstruction ⟨s,d,u,es⟩ ≠ none → KillCut installed (h ++ [⟨s,d,u,es⟩]) u) :
    KillCut installed (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases idle : parentInstruction ⟨s,d,u,es⟩ = none
  · exact kill_idle rows inv src target step quiet idle
  · exact rest idle

end ProvableZdr.Gate.Proof.QuietRest
