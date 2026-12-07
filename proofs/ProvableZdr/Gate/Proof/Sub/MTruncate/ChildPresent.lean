import ProvableZdr.Gate.Proof.Sub.MTruncate.ChildPresentDefs
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds

/-! `ChildPresentNoFailedWait` by induction along the history.

A positive PID-1 fork puts the returned child in the table (`ForkPresent`). Across any other
edge the outstanding child's process survives (`ChildSurvivesEdge`), unless the edge is a PID-1
`wait4` that records a negative value or the child's PID. The first is excluded by the premise;
the second clears the child, since the wait names the outstanding child (`WaitArgOutstanding`)
and has no options (PID 1's measured call row). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- The outstanding child's process survives an edge, unless the edge is a PID-1 `wait4` that
records a negative value or the child's PID. -/
def ChildSurvivesEdge (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState} {es : List Event}
    {tid : Tid}, Invariant installed h s w → Src h s → Engine.step P s d = .next u es →
    outstandingChild h = some tid → (s.external.process? tid.toProcessId).isSome = true →
    (u.external.process? tid.toProcessId).isSome = true ∨
    ∃ (c : Call) (n : Int), (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧
      c.result = some n ∧ (n < 0 ∨ n = Int.ofNat tid.val)

/-- A positive PID-1 fork leaves the returned child's process in the table. -/
def ForkPresent (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState} {es : List Event}
    {c : Call} {n : Int}, Invariant installed h s w → Src h s → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → 0 < n →
    (u.external.process? (⟨n.toNat⟩ : Tid).toProcessId).isSome = true

/-- A PID-1 `wait4` at edge `k` of a history names the child outstanding before it, while no
PID-1 `wait4` before it has failed. -/
def WaitArgOutstanding (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Src h s →
    (∀ {pre : List Edge} {x : Edge} {tail : List Edge}, h = pre ++ x :: tail → Src pre x.before) →
    ∀ (k : Nat) (x : Edge) (c : Call) (tid : Tid), h[k]? = some x → x.call = some c → c.tid = pid1 →
    c.nr = 61 → outstandingChild (h.take k) = some tid →
    (∀ y ∈ h.take k, ∀ (c' : Call) (n : Int), y.call = some c' → c'.tid = pid1 → c'.nr = 61 →
      c'.result = some n → 0 ≤ n) →
    c.args.arg1 = BitVec.ofNat 64 tid.val

/-- A PID-1 `wait4` has no options: its measured call row, pending or blocked. -/
theorem pid1_wait_flags {s : KernelState} {d : Decision} {u : KernelState} {es : List Event} {c : Call}
    (mi : MachineInv s) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 61) :
    c.args.arg3 = 0 := by
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨actor,num,raw,rval⟩ := c
    change actor = pid1 at pid
    subst actor
    obtain ⟨ref,_,number,regs,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl call
    obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
    obtain ⟨flags,_⟩ := row.wait (number.symm.trans nr)
    rw [← regs] at flags
    exact flags
  · rw [pid] at dec
    obtain ⟨_,task,entry,wt,found,phase,number,args,_⟩ := Contracts.Attempt.call_resume dec call
    obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.blocked found phase
    obtain ⟨flags,_⟩ := row.wait (number.symm.trans nr)
    rw [args]
    exact flags

/-- How an edge can leave `tid` outstanding: a positive PID-1 fork returned it, or it was
outstanding and the edge is not a PID-1 `wait4` that collects it. -/
theorem childAfter_cases {o : Option Tid} {e : Edge} {tid : Tid} (after : childAfter o e = some tid) :
    (∃ (c : Call) (n : Int), e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n ∧ 0 < n ∧
      tid = ⟨n.toNat⟩) ∨
    (o = some tid ∧ ∀ (c : Call) (n : Int), e.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → ¬ (n = Int.ofNat tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧
        c.args.arg3 = 0)) := by
  unfold childAfter at after
  cases got : e.call with
  | none =>
    simp only [got] at after
    exact .inr ⟨after, fun c n call => by cases call⟩
  | some c =>
    simp only [got] at after
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ite_false] at after
      split at after
      · rename_i n fork result
        split at after
        · rename_i pos
          exact .inl ⟨c, n, rfl, who, fork, result, pos, (Option.some.inj after).symm⟩
        · refine .inr ⟨after, fun c' n' call' _ nr' _ _ => ?_⟩
          cases Option.some.inj call'
          omega
      · rename_i n wait result
        split at after
        · rename_i t
          split at after
          · cases after
          · rename_i kept
            obtain rfl := Option.some.inj after
            refine .inr ⟨rfl, fun c' n' call' _ _ res' cleared => ?_⟩
            cases Option.some.inj call'
            rw [result] at res'
            cases Option.some.inj res'
            exact kept cleared
        · cases after
      · rename_i other57 other61
        refine .inr ⟨after, fun c' n' call' _ nr' res' _ => ?_⟩
        cases Option.some.inj call'
        exact other61 n' nr' res'
    · simp only [who, ne_eq, not_false_eq_true, ite_true] at after
      refine .inr ⟨after, fun c' n' call' who' _ _ _ => ?_⟩
      cases Option.some.inj call'
      exact who who'

/-- The outstanding child's process is present while no PID-1 `wait4` has failed. -/
theorem childPresentNoFailedWait {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (survive : ChildSurvivesEdge Src) (fork : ForkPresent Src) (waitArg : WaitArgOutstanding Src) :
    ChildPresentNoFailedWait Src := by
  intro h s w inv src srcPast tid tracked clean
  let Q : List Edge → KernelState → Prop := fun g k => ∀ tid : Tid, outstandingChild g = some tid →
    (∀ x ∈ g, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → 0 ≤ n) →
    (k.external.process? tid.toProcessId).isSome = true
  have walk : ∀ {hist : List Edge} {last : KernelState}, Reached installed hist last →
      (∀ {pre : List Edge} {e : Edge} {tail : List Edge}, hist = pre ++ e :: tail →
        Q pre e.before → Q (pre ++ [e]) e.after) → Q hist last := by
    intro hist last reached
    induction reached with
    | boot _ _ =>
      intro _ tid none_ _
      cases none_
    | @snoc g k d v events _ _ ih =>
      intro frames
      have prev := ih (fun {pre e tail} split =>
        frames (pre := pre) (e := e) (tail := tail ++ [⟨k,d,v,events⟩]) (by rw [split]; simp))
      exact frames (pre := g) (e := ⟨k,d,v,events⟩) (tail := []) (by simp) prev
  refine walk inv.reached ?_ tid tracked clean
  intro pre e tail split prior t now cleanNow
  have mem : e ∈ h := by rw [split]; simp
  have at_ : h[pre.length]? = some e := by rw [split]; simp
  obtain ⟨_, source⟩ := inv.prefix pre.length e at_
  have takeEq : h.take pre.length = pre := by rw [split]; simp
  rw [takeEq] at source
  have step := reached_edge_step inv.reached mem
  have cleanPre : ∀ x ∈ pre, ∀ (c : Call) (n : Int), x.call = some c → c.tid = pid1 → c.nr = 61 →
      c.result = some n → 0 ≤ n := fun x hx => cleanNow x (List.mem_append_left _ hx)
  rw [outstandingChild_snoc] at now
  rcases childAfter_cases now with ⟨c, n, call, pid, nr, res, pos, rfl⟩ | ⟨old, notCleared⟩
  · obtain ⟨s0,d0,u0,es0⟩ := e
    exact fork source (srcPast split) step call pid nr res pos
  · have before := prior t old cleanPre
    have mi : MachineInv e.before := srcMachine (srcPast split)
    obtain ⟨s0,d0,u0,es0⟩ := e
    rcases survive source (srcPast split) step old before with alive | ⟨c, n, call, pid, nr, res, bad⟩
    · exact alive
    · exfalso
      rcases bad with neg | eq
      · have := cleanNow _ (List.mem_append_right _ (List.mem_singleton_self _)) c n call pid nr res
        omega
      · exact notCleared c n call pid nr res ⟨eq, waitArg inv src srcPast pre.length _ c t at_ call pid nr
          (by rw [takeEq]; exact old) (by rw [takeEq]; exact cleanPre), pid1_wait_flags mi call pid nr⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
