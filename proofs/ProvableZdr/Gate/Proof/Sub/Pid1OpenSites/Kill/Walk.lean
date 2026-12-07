import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk
import ProvableZdr.Gate.Proof.Files.ModelExecCut
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

/-! # A backward walk inside the child window

`stepBackW` is `NoChild.stepBack` without `Solo`: while a child is outstanding, other tasks run
between two PID-1 instructions. The last PID-1 instruction before a selected state comes from
`lastBranch` as before. Across the later edges:

* PID 1's context is kept: each such edge runs another task or is a kernel decision, and PID 1 is
  visible before it (`idleAt`), so it is neither completing a saved call nor running
  (`Census.nonPid1Frame_step`, `idle_back`);
* the session is kept: PID 1 is visible before the edge, so the edge reports no PID-1 call
  (`no_pid1_call`), and the monitor ignores other tasks' calls (`Files.observe_other`). The
  instruction itself reports no call (`run_call`).

So the session at the state is the session before the instruction (`session_tail`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open NoChild Sub.Kept

/-- The session collects. -/
def Coll (h : List Edge) : Prop :=
  ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

/-- An edge before which PID 1 is visible reports no PID-1 call. -/
theorem no_pid1_call {x : Edge} {t : BitVec 64} (at_ : parentAt x.before t) :
    ∀ c, x.call = some c → c.tid ≠ pid1 := by
  obtain ⟨ctx, shown, _⟩ := at_
  intro c call who
  cases d : x.decision with
  | reply a =>
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    rcases c with ⟨tid, nr, args, res⟩
    dsimp only at who ref found phase
    subst who
    simp [Control.scrubContext, found, phase] at shown
  | resume tid a =>
    obtain ⟨same, task, entry, wt, found, phase, _⟩ := Contracts.Attempt.call_resume d call
    rw [← same, who] at found
    simp [Control.scrubContext, found, phase] at shown
  | _ => simp [Edge.call, d] at call

theorem monAt_snoc_session (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).session = (observe installed (monAt installed h) e).session := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Edges without a PID-1 call keep the session. -/
theorem session_tail (pre tail : List Edge)
    (quiet : ∀ x ∈ tail, ∀ c, x.call = some c → c.tid ≠ pid1) :
    (monAt installed (pre ++ tail)).session = (monAt installed pre).session := by
  induction tail generalizing pre with
  | nil => simp
  | cons x rest ih =>
    rw [show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp,
      ih (pre ++ [x]) (fun y m => quiet y (List.mem_cons_of_mem _ m)), monAt_snoc_session,
      (Files.observe_other _ x (quiet x List.mem_cons_self)).session]

/-- The invariant at the source of every edge of the history. -/
theorem invs_of {h s w} (inv : Invariant installed h s w) :
    ∀ x ∈ h, ∃ hp v, Invariant installed hp x.before v := by
  intro x mem
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v, i⟩ := inv.prefix n x hn
  exact ⟨_, v, i⟩

/-- PID 1 visible: no saved call. -/
theorem not_carries {s : KernelState} {ctx : LinuxUser.Machine.ThreadContext} {task : Task}
    {entry : SyscallEntry} (shown : Control.scrubContext s = some ctx)
    (found : s.external.task? pid1 = some task) : ¬ Coverage.Carries task.phase entry := by
  intro c
  rcases c with e | ⟨_, e⟩ | ⟨_, e⟩ <;> simp [Control.scrubContext, found, e] at shown

/-- Across edges on which PID 1 stays visible at `target` without running, its context is kept. -/
theorem idle_back {a tail t} {target : BitVec 64} (path : DispatcherPath a tail t)
    {ctx : LinuxUser.Machine.ThreadContext} :
    (∀ x ∈ tail, ∃ hp v, Invariant installed hp x.before v) → (∀ x ∈ tail, MachineInv x.before) →
    (∀ x ∈ tail, idleAt x target) → Control.scrubContext t = some ctx →
    Control.scrubContext a = some ctx := by
  induction path with
  | nil => intro _ _ _ shown; exact shown
  | @cons s d u es rest t step _ _ ih =>
    intro invs machines quiet shown
    have mid := ih (fun x m => invs x (List.mem_cons_of_mem _ m))
      (fun x m => machines x (List.mem_cons_of_mem _ m)) (fun x m => quiet x (List.mem_cons_of_mem _ m))
      shown
    obtain ⟨hp, v, inv⟩ := invs _ List.mem_cons_self
    obtain ⟨none_, ⟨c0, at0, _⟩, _⟩ := quiet _ List.mem_cons_self
    have notOwn : ∀ i, d = .run i → ¬ Control.selected s := by
      intro i eq sel
      simp [parentInstruction, eq, sel.1, sel.2] at none_
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv
      (machines _ List.mem_cons_self) step notOwn
    rcases frame.visible ctx mid with prev | ⟨old, entry, _, was, carries, _⟩
    · exact prev
    · exact (not_carries at0 was carries).elim

/-- The conditions of `lastBranch` on the target. -/
def BackW (n : Nat) : Prop := 0x400000 < n ∧ n < 0x407000 ∧ savedContinuation n = false ∧
  n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n)

instance (n : Nat) : Decidable (BackW n) := by unfold BackW; infer_instance

/-- The source facts at the source of an earlier edge (`NoChild.sourceFacts_at`, which lies in
`NoChild/PathB.lean`, above this file). -/
theorem srcBefore {h s pre e tail} (src : SourceFacts h s) (cut : h = pre ++ e :: tail) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact ⟨mi,extra,fun {front x rest} split =>
    src.past (pre := front) (tail := rest ++ e :: tail) (by simp [cut,split])⟩

/-- One PID-1 instruction back from a selected state with source facts, inside or outside the
child window. The fact `Q` of the state's registers holds after the instruction, and the step
gets the source facts at its source. -/
theorem stepBackW_src {h s w} {target : BitVec 64}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = target) (ok : BackW target.toNat) (Q : KernelState → Prop)
    (view : ∀ {u}, LinuxUser.Machine.ThreadContext.capture u =
      LinuxUser.Machine.ThreadContext.capture s → Q s → Q u)
    (step : ∀ {pre t v i u es}, pre.length < h.length → Invariant installed pre t v →
      SourceFacts pre t → Control.selected t → t.RIP.toNat ∈ preds target.toNat →
      Engine.step P t (.run i) = .next u es → KernelTables t u ∧ (u.RIP = target → Q u → Coll pre)) :
    Q s → Coll h := by
  obtain ⟨lo,hi,saved,single,table,crypto⟩ := ok
  obtain ⟨pre,e,idle,v,i,split,before,run,on,ran,_,quiet,origin⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine lo hi saved single table crypto
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have mem : e.before.RIP.toNat ∈ preds target.toNat := by
    unfold preds
    rcases origin with adj | listed
    · simp [adj]
    · simp [listed]
  have len : pre.length < h.length := by
    rw [split, List.length_append, List.length_cons]; omega
  obtain ⟨tables,carry⟩ := step len before (srcBefore src split) on mem ran
  have selA : Control.selected e.after := by
    unfold KernelTables at tables
    unfold Control.selected
    rw [tables]
    exact on
  have inH : ∀ x ∈ idle, x ∈ h := fun x m => by rw [split]; simp [m]
  have shownA := idle_back (last_segment (e := e) (split ▸ inv.reached)).2
    (fun x m => invs_of inv x (inH x m)) (fun x m => src.prefixMachine x (inH x m)) quiet
    (Control.activeContext sel.1 sel.2)
  have cap : LinuxUser.Machine.ThreadContext.capture e.after =
      LinuxUser.Machine.ThreadContext.capture s :=
    Option.some.inj ((Control.activeContext selA.1 selA.2).symm.trans shownA)
  have rip : e.after.RIP = target := (congrArg (·.RIP) cap).trans pc
  intro q
  obtain ⟨keys,j,r,phase⟩ := carry rip (view cap q)
  have sess : (monAt installed h).session = (monAt installed pre).session := by
    rw [split, show pre ++ e :: idle = pre ++ (e :: idle) from rfl]
    refine session_tail pre (e :: idle) ?_
    intro x m c call
    rcases List.mem_cons.mp m with rfl | m
    · rw [run_call run] at call; cases call
    · exact no_pid1_call (quiet x m).2.1 c call
  exact ⟨keys,j,r,by rw [sess]; exact phase⟩

/-- A register fact transported along an equal context. -/
theorem capReg (r : Syntax.Reg) (F : BitVec 64 → Prop) {u s : KernelState}
    (cap : LinuxUser.Machine.ThreadContext.capture u = LinuxUser.Machine.ThreadContext.capture s)
    (q : F (s.regValue r)) : F (u.regValue r) := by
  rwa [regValue_of_gpr (congrArg (·.GPR) cap) r]

/-- A flag fact transported along an equal context. -/
theorem capFlags (F : StatusFlags → Prop) {u s : KernelState}
    (cap : LinuxUser.Machine.ThreadContext.capture u = LinuxUser.Machine.ThreadContext.capture s)
    (q : F (StatusFlags.ofRFLAGS s.RFLAGS)) : F (StatusFlags.ofRFLAGS u.RFLAGS) := by
  have eq : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) cap
  rw [eq]; exact q

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
