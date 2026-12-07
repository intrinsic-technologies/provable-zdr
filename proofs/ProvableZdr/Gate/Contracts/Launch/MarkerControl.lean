import ProvableZdr.Gate.Contracts.Launch.Marker
import ProvableZdr.Gate.Contracts.Launch.MarkerHistory
import ProvableZdr.Gate.Contracts.Launch.BeforeFork

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser
namespace MarkerHistory

/-- Before the child's lifetime, no physical reply can install an image for its TID. -/
theorem absent {e : Edge} {tid} (noTask : e.before.external.task? tid = none) :
    executed e tid = false := by
  unfold executed
  cases e.decision <;> try rfl
  dsimp only [Id.run]
  split <;> simp [noTask, pure]

theorem no_outstanding {e : Edge} {tid : Tid} {h w} (inv : Invariant installed h e.before w)
    (other : tid ≠ pid1) (free : outstandingChild h ≠ some tid) : executed e tid = false := by
  apply absent
  cases atTid : e.before.external.task? tid with
  | none => rfl
  | some task =>
    have present : tid ∈ e.before.external.tasks := by
      change e.before.external.tasks.get? tid = some task at atTid
      simpa using Option.isSome_of_eq_some atTid
    exact (free ((inv.endpoint.refined.lifetime.domain.task tid present).resolve_left other).symm).elim

theorem before_fork {base prior tail : List Edge} {s w tid}
    (inv : Invariant installed (base ++ prior ++ tail) s w) (other : tid ≠ pid1)
    (start : outstandingChild base = none)
    (first : ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 57 →
      ∀ n, c.result = some n → n ≤ 0) : ∀ e ∈ prior, executed e tid = false := by
  intro e mem
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  have empty := ChildPremises.outstanding_none_before_fork base left start
    (fun x hx => first x (List.mem_append_left _ hx))
  let pre := base ++ left
  have split : base ++ (left ++ e :: right) ++ tail = pre ++ e :: (right ++ tail) := by
    simp [pre,List.append_assoc]
  rw [split] at inv
  obtain ⟨_,source⟩ := inv.prefix pre.length e (by simp)
  apply no_outstanding source other
  rw [show (pre ++ e :: (right ++ tail)).take pre.length = pre by simp, empty]
  simp

private theorem empty_before_edge {h : List Edge} {e : Edge}
    (noWait : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (empty : outstandingChild (h ++ [e]) = none) : outstandingChild h = none := by
  cases live : outstandingChild h with
  | none => rfl
  | some child =>
    rw [outstandingChild_snoc,live] at empty
    cases seen : e.call with
    | none => simp [childAfter,seen] at empty
    | some c =>
      by_cases parent : c.tid = pid1
      · have wait := noWait c seen parent
        unfold childAfter at empty
        simp only [seen,parent,ne_eq,not_true_eq_false,ite_false] at empty
        split at empty <;> simp_all (config := { iota := true })
        split at empty <;> contradiction
      · simp [childAfter,seen,parent] at empty

/-- A prefix with no parent wait4 cannot turn a live child into an empty
lifetime. This also covers a fork selecting a different positive PID. -/
theorem empty_before_no_wait (h rest : List Edge)
    (noWait : ∀ e ∈ rest, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (empty : outstandingChild (h ++ rest) = none) : outstandingChild h = none := by
  induction rest generalizing h with
  | nil => simpa using empty
  | cons e es ih =>
    apply empty_before_edge (e := e) (noWait e List.mem_cons_self)
    apply ih (h ++ [e]) (fun x mem => noWait x (List.mem_cons_of_mem _ mem))
    simpa [List.append_assoc] using empty

/-- When the fork is issued with an empty lifetime, the actual wait-free
prefix selected by ChildOutcome contains no exec by the prospective child. -/
theorem pre_fork_no_exec {base prior tail : List Edge} {s w tid}
    (inv : Invariant installed (base ++ prior ++ tail) s w) (other : tid ≠ pid1)
    (empty : outstandingChild (base ++ prior) = none)
    (noWait : ∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 61) :
    ∀ e ∈ prior, executed e tid = false := by
  intro e member
  obtain ⟨left,right,rfl⟩ := List.append_of_mem member
  let pre := base ++ left
  have split : base ++ (left ++ e :: right) ++ tail = pre ++ e :: (right ++ tail) := by simp [pre,List.append_assoc]
  obtain ⟨_,source⟩ := inv.prefix pre.length e (by simp [split])
  have zero := empty_before_no_wait pre (e :: right)
    (fun x inTail => noWait x (List.mem_append_right left inTail)) (by simpa [pre,List.append_assoc] using empty)
  apply no_outstanding source other
  rw [split,show (pre ++ e :: (right ++ tail)).take pre.length = pre by simp,zero]
  simp

/-- The reply to PID 1's fork is outside the child's exec path, including
when the kernel chooses a TID that it has used in an earlier request. -/
theorem parent_call {e : Edge} {tid : Tid} {c} (seen : e.call = some c)
    (who : c.tid = pid1) (other : tid ≠ pid1) : executed e tid = false := by
  cases decision : e.decision <;> try { unfold executed; rw [decision]; rfl }
  by_cases current : e.before.external.current = some tid
  · cases pending : e.before.external.pendingSyscall? tid with
    | none => simp [Edge.call, decision, current, pending] at seen
    | some entry =>
      simp [Edge.call, decision, current, pending] at seen
      subst c
      exact (other who).elim
  · simp [executed, decision, current, Id.run, pure, bne_iff_ne]

/-- One edge either stays within the current gate block (including a peer or
a syscall wrapper) or takes a successor of the measured terminator. -/
inductive BlockStep : Nat → Nat → Prop where
  | stay (pc) : BlockStep pc pc
  | jump {pc dst} : ChildControl.atBlock pc = some (.jump dst) → BlockStep pc dst
  | branch {pc yes no dst} : ChildControl.atBlock pc = some (.branch yes no) →
      (dst = yes ∨ dst = no) → BlockStep pc dst
  | returned {pc name ret} : ChildControl.atBlock pc = some (.invoke name ret) →
      name ≠ ChildControl.execName → BlockStep pc ret

/-- A chronological lowering of the post-write edges, including scheduler
and parent edges. A committed exec has its wrapper as the current terminator. -/
inductive BlockHistory (tid : Tid) : Nat → List Edge → Prop where
  | nil (pc) : BlockHistory tid pc []
  | cons {pc next e tail} : (executed e tid = true →
      ∃ ret, ChildControl.atBlock pc = some (.invoke ChildControl.execName ret)) →
      BlockStep pc next → BlockHistory tid next tail → BlockHistory tid pc (e :: tail)

private theorem route_to_exec {tid pc edges e} (walk : BlockHistory tid pc edges)
    (mem : e ∈ edges) (hit : executed e tid = true) :
    ∃ calls, ChildControl.Route ChildControl.Phase.block_0x405db1 ChildControl.atBlock pc calls true := by
  induction walk with
  | nil => cases mem
  | cons site advance _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨_,call⟩ := site hit
      exact ⟨_,.exec call⟩
    · obtain ⟨_,tail⟩ := ih later
      cases advance with
      | stay => exact ⟨_,tail⟩
      | jump jump => exact ⟨_,.jump jump tail⟩
      | branch branch chosen => exact ⟨_,.branch branch chosen tail⟩
      | returned call name => exact ⟨_,.invoke call name tail⟩

/-- For an exec after the child's successful one-byte write, lower its
intervening child instructions to a path starting in the reporter block. -/
def ReporterContinuation (tid : Tid) (status : PipeId) (suffix : List Edge) : Prop :=
  ∀ pre write post, suffix = pre ++ write :: post →
      ∀ c file, write.call = some c → c.tid = tid → c.nr = 1 → c.args.arg3 = 1 →
        write.callFile c = some file → file.target = .pipe status → c.result = some 1 →
        BlockHistory tid ChildControl.Phase.block_0x405db1 post

/-- A missing task, or a child installed in inode 4, is outside the gate's
status reporter. The request ends before the TID can be allocated again. -/
def outsideReporter (s : KernelState) (tid : Tid) : Prop :=
  ∀ t, s.external.task? tid = some t →
    ((s.external.space? t.space).bind (·.executable)) = some 4

/-- The kernel at a cut of the post-fork trace. Every in-range nonzero
index uses the recorded post-state of the preceding decision. -/
def stateAt (afterFork : KernelState) (suffix : List Edge) : Nat → KernelState
  | 0 => afterFork
  | i+1 => (suffix[i]?.map Edge.after).getD afterFork

/-- Physical provenance up to the parent's one-byte read. The lifetime
condition concerns inode 4 and is stable when the original TID is reaped. -/
def StatusRead (afterFork : KernelState) (suffix : List Edge) (tid : Tid) (status : PipeId) (byte : UInt8) : Prop :=
  let cut := stateAt afterFork suffix
  Llama2c.pipeBytes afterFork status = [] ∧
  (∃ upto pipe, upto ≤ suffix.length ∧ (cut upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte]) ∧
  (∀ i e, suffix[i]? = some e → byte ∉ Llama2c.pipeBytes (cut i) status →
    byte ∈ Llama2c.pipeBytes (cut (i+1)) status →
    Contracts.Attempt.preExecObservation tid status e = some .markerWritten) ∧
  (∀ i e, suffix[i]? = some e → (outsideReporter (cut i) tid ∨ executed e tid = true) →
    outsideReporter (cut (i+1)) tid) ∧
  ∀ i e, suffix[i]? = some e → Contracts.Attempt.preExecObservation tid status e = some .markerWritten →
    ¬ outsideReporter (cut i) tid

/-- Use the parent's physical peek even if an earlier observation was a
blocked write. An exec enters the engine image, which persists until reap.
The successful status write itself is issued from the gate image. -/
theorem after_fork_of_peek {tid : Tid} {status : PipeId} (suffix : List Edge)
    (cut : Nat → KernelState) (upto : Nat) (byte : UInt8)
    (bound : upto ≤ suffix.length) (fresh : Llama2c.pipeBytes (cut 0) status = [])
    {pipe : Pipe} (found : (cut upto).external.pipe? status = some pipe) (peek : pipe.peek 1 = [byte])
    (writer : ∀ i e, suffix[i]? = some e → byte ∉ Llama2c.pipeBytes (cut i) status →
      byte ∈ Llama2c.pipeBytes (cut (i+1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten)
    (image : ∀ i e, suffix[i]? = some e → (outsideReporter (cut i) tid ∨ executed e tid = true) →
      outsideReporter (cut (i+1)) tid)
    (report : ∀ i e, suffix[i]? = some e →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten → ¬ outsideReporter (cut i) tid)
    (route : ReporterContinuation tid status suffix) : ∀ e ∈ suffix, executed e tid = false := by
  have n : (suffix.take upto).length = upto := List.length_take_of_le bound
  have globalPos {i : Nat} {e : Edge} (pos : (suffix.take upto)[i]? = some e) : suffix[i]? = some e := by
    rw [List.getElem?_take] at pos
    split at pos <;> first | exact pos | contradiction
  obtain ⟨k,write,idx,obs,_⟩ := ChildPremises.first_marker_write_of_status_peek
    (suffix.take upto) cut byte fresh (by simpa only [n] using found) peek (fun i e ix => writer i e (globalPos ix))
  have atWrite := globalPos idx
  have held := report k write atWrite obs
  obtain ⟨c,file,call,who,nr,size,fd,target,one⟩ := ChildPremises.marker_write_call obs
  have split : suffix = suffix.take k ++ write :: suffix.drop (k+1) := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atWrite
    have drop := List.drop_eq_getElem_cons lt
    rw [eq] at drop
    rw [← drop, List.take_append_drop]
  have walk := route _ write _ split c file call who nr size fd target one
  intro e mem
  cases ran : executed e tid with
  | false => rfl
  | true =>
    rw [split] at mem
    rcases List.mem_append.mp mem with early | rest
    · obtain ⟨j,ix⟩ := List.getElem?_of_mem early
      have hj := (List.getElem?_eq_some_iff.mp ix).1
      have lt : j < k := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
      rw [List.getElem?_take_of_lt lt] at ix
      have start := image j e ix (.inr ran)
      have persist : ∀ d, j+1 ≤ d → d ≤ k → outsideReporter (cut d) tid := by
        intro d
        induction d with
        | zero => omega
        | succ d ih =>
          intro lo hi
          by_cases eq : d = j
          · simpa [eq] using start
          · have len : d < suffix.length := by have := (List.getElem?_eq_some_iff.mp atWrite).1; omega
            exact image d _ (List.getElem?_eq_getElem len) (.inl (ih (by omega) (by omega)))
      exact (held (persist k (by omega) (Nat.le_refl _))).elim
    · rcases List.mem_cons.mp rest with rfl | later
      · simp [Contracts.Attempt.preExecObservation,ran] at obs
      · obtain ⟨_,path⟩ := route_to_exec walk later ran
        exact (ChildControl.marker_excludes_exec path).elim

theorem attempt {edges prior fork suffix tid status c}
    (cut : edges = prior ++ fork :: suffix) (before : ∀ x ∈ prior, executed x tid = false)
    (parent : fork.call = some c) (who : c.tid = pid1) (other : tid ≠ pid1)
    {byte : UInt8} (read : StatusRead fork.after suffix tid status byte)
    (route : ReporterContinuation tid status suffix) : ∀ e ∈ edges, executed e tid = false := by
  intro e mem
  rw [cut] at mem
  rcases List.mem_append.mp mem with early | rest
  · exact before e early
  · rcases List.mem_cons.mp rest with rfl | later
    · exact parent_call parent who other
    · obtain ⟨fresh,⟨upto,_,bound,found,peek⟩,writer,image,report⟩ := read
      exact after_fork_of_peek suffix (stateAt fork.after suffix) upto byte bound fresh found peek writer image report route e later

end MarkerHistory
end ProvableZdr.Gate.Proof
