import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWrap

/-! The child-slot invariant `G` and the history facts its induction uses.

While a child `tid` is live, PID 1's visible context sits at a position `CtxPos`: not dead; in
the fork window with the fork result in RAX; or elsewhere with ACTIVE = 1 and slot = `tid`
(`Mem`, waived on the four lanes) and the register and flag facts of `Facts`. A carried PID-1
syscall entry satisfies `EntryPos`: a wait4 entry names `tid`, and any entry that returns to a
plain PC sees `Mem`. A pending fork satisfies `ForkPend` whether or not a child is live. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs CallSetup

def tidV (tid : Tid) : BitVec 64 := BitVec.ofNat 64 tid.val

def zf (ctx : ThreadContext) : Bool := (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF
def sf (ctx : ThreadContext) : Bool := (StatusFlags.ofRFLAGS ctx.RFLAGS).SF

/-- ACTIVE is 1 and the child slot holds `tid`. -/
def Mem (s : KernelState) (tid : Tid) : Prop :=
  Control.gateByte s 0x44e001 = some 1 ∧
    ∀ j < 8, Control.gateByte s (0x451098 + j) = some (storedByte (tidV tid) j)

structure Facts (n : Nat) (tid : Tid) (ctx : ThreadContext) : Prop where
  carry : ∀ r, carrier n = some r → ctx.get r = tidV tid
  kill : ∀ r, killCall n = some r → ctx.get .rdi = ctx.get r
  rdi : rdiTid n = true → ctx.get .rdi = tidV tid
  zSet : n = 0x40060e → zf ctx = true
  zClear : n = 0x40061e → zf ctx = false

structure ForkWin (n : Nat) (tid : Tid) (ctx : ThreadContext) (s : KernelState)
    (head : Option CallFrame) : Prop where
  rax : ctx.get .rax = tidV tid
  rbx : ctx.get .rbx = 0x44e040
  active : Control.gateByte s 0x44e001 = some 1
  frame : n = 0x400216 → ∃ f, head = some f ∧ f.edge.before.RIP = 0x4037a5
  tested : n = 0x4037ad → sf ctx = false ∧ zf ctx = false
  signed : n = 0x4037b3 → zf ctx = false

structure CtxPos (head : Option CallFrame) (s : KernelState) (tid : Tid) (ctx : ThreadContext) : Prop where
  alive : deadPC ctx.RIP.toNat = false
  fork : tailPC ctx.RIP.toNat = false → forkPC ctx.RIP.toNat = true → ForkWin ctx.RIP.toNat tid ctx s head
  mem : tailPC ctx.RIP.toNat = false → forkPC ctx.RIP.toNat = false → lanePC ctx.RIP.toNat = false → Mem s tid
  facts : Facts ctx.RIP.toNat tid ctx

structure EntryPos (s : KernelState) (tid : Tid) (entry : SyscallEntry) : Prop where
  notFork : entry.returnPoint.rip.toNat ≠ 0x400216
  notOpen : entry.returnPoint.rip.toNat ≠ 0x4003e8
  wait : entry.returnPoint.rip.toNat = 0x400272 → (Engine.syscallArguments entry.context).arg1 = tidV tid
  mem : entry.returnPoint.rip.toNat ≠ 0x400272 → entry.returnPoint.rip.toNat ≠ 0x4000b0 → Mem s tid

def ForkPend (h : List Edge) (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    entry.returnPoint.rip.toNat = 0x400216 →
    entry.context.get .rbx = 0x44e040 ∧ Control.gateByte s 0x44e001 = some 1 ∧
      ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP = 0x4037a5

def Bounds (h : List Edge) : Prop :=
  ∀ tid, outstandingChild h = some tid → 1 < tid.val ∧ tid.val < pidMaxLimit

structure G (h : List Edge) (s : KernelState) : Prop where
  bounds : Bounds h
  pend : ForkPend h s
  ctx : ∀ tid, Live h tid → ∀ ctx, Control.scrubContext s = some ctx →
    CtxPos (callStack h).head? s tid ctx
  entry : ∀ tid, Live h tid → ∀ task entry, s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → EntryPos s tid entry

/-! ### History -/

/-- Steps that complete no PID-1 fork or wait4 keep the outstanding child. -/
theorem childAfter_quiet {e : Edge} (quiet : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61)
    (old : Option Tid) : childAfter old e = old := by
  unfold childAfter
  cases call : e.call with
  | none => rfl
  | some c =>
    simp only
    by_cases who : c.tid = pid1
    · obtain ⟨n57,n61⟩ := quiet c call who
      simp only [who, ne_eq, not_true_eq_false, ↓reduceIte]
      split <;> simp_all
    · simp [who]

/-- A child live after a step was live before it, or the step is a positive PID-1 fork result. -/
theorem live_snoc {h : List Edge} {e : Edge} {tid : Tid} (live : Live (h ++ [e]) tid) :
    Live h tid ∨ ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n ∧ 0 < n ∧
      tid = ⟨n.toNat⟩ := by
  obtain ⟨out,fresh⟩ := live
  have notFailed : ¬ FailedOn h tid := fun old => fresh (old.mono [e])
  rw [outstandingChild_snoc] at out
  unfold childAfter at out
  cases call : e.call with
  | none => simp only [call] at out; exact .inl ⟨out,notFailed⟩
  | some c =>
    simp only [call] at out
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ↓reduceIte] at out
      split at out
      · rename_i n nr res
        by_cases pos : 0 < n
        · simp only [pos, ↓reduceIte, Option.some.injEq] at out
          exact .inr ⟨c,n,rfl,who,nr,res,pos,out.symm⟩
        · simp only [pos, ↓reduceIte] at out
          exact .inl ⟨out,notFailed⟩
      · split at out
        · split at out
          · cases out
          · exact .inl ⟨out,notFailed⟩
        · cases out
      · exact .inl ⟨out,notFailed⟩
    · simp only [who, ne_eq, not_false_eq_true, ↓reduceIte] at out
      exact .inl ⟨out,notFailed⟩

theorem live_of_call_none {h : List Edge} {e : Edge} {tid : Tid} (none : e.call = none)
    (live : Live (h ++ [e]) tid) : Live h tid := by
  rcases live_snoc live with old | ⟨c,_,call,_⟩
  · exact old
  · rw [none] at call; cases call

/-- A quiet span after the prefix keeps a child live back to the prefix. -/
theorem live_quiet {pre body : List Edge} {x : Edge} {tid : Tid} (first : x.call = none)
    (quiet : ∀ y ∈ body, ∀ c, y.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61)
    (live : Live (pre ++ x :: body) tid) : Live pre tid := by
  obtain ⟨out,fresh⟩ := live
  refine ⟨?_,fun old => fresh (by simpa using old.mono (x :: body))⟩
  have keep : ∀ (ys : List Edge), (∀ y ∈ ys, ∀ c, y.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61) →
      ∀ c, ys.foldl childAfter c = c := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro q c
      simp only [List.foldl_cons]
      rw [childAfter_quiet (q y List.mem_cons_self)]
      exact ih (fun z mem => q z (List.mem_cons_of_mem _ mem)) c
  have whole : outstandingChild (pre ++ x :: body) = outstandingChild pre := by
    unfold outstandingChild
    rw [List.foldl_append]
    apply keep
    intro y mem c call who
    rcases List.mem_cons.mp mem with rfl | inner
    · rw [first] at call; cases call
    · exact quiet y inner c call who
  rw [← whole]
  exact out

/-- A failed PID-1 wait4 on `tid` is recorded. -/
theorem failedOn_snoc {h : List Edge} {e : Edge} {c : Call} {n : Int} {tid : Tid}
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 61) (res : c.result = some n)
    (neg : n < 0) (arg : c.args.arg1 = tidV tid) : FailedOn (h ++ [e]) tid :=
  ⟨h.length,e,c,n,by simp,call,who,nr,res,neg,arg⟩

/-- A successful PID-1 wait4 on the outstanding child collects it. -/
theorem collected_snoc {h : List Edge} {e : Edge} {c : Call} {tid : Tid}
    (out : outstandingChild h = some tid) (call : e.call = some c) (who : c.tid = pid1)
    (nr : c.nr = 61) (res : c.result = some (Int.ofNat tid.val)) (arg : c.args.arg1 = tidV tid)
    (opts : c.args.arg3 = 0) : outstandingChild (h ++ [e]) = none := by
  rw [outstandingChild_snoc, out]
  unfold childAfter
  simp only [call, who, ne_eq, not_true_eq_false, ↓reduceIte, nr, res]
  simp [arg, opts, tidV]

/-! ### Phases -/

theorem carries_unique {phase : Task.Phase} {a b : SyscallEntry} (ha : Coverage.Carries phase a)
    (hb : Coverage.Carries phase b) : a = b := by
  rcases ha with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases hb with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq <;> rfl

theorem scrub_not_carries {s : KernelState} {ctx : ThreadContext}
    (vis : Control.scrubContext s = some ctx) {task : Task} (found : s.external.task? pid1 = some task)
    {entry : SyscallEntry} (carry : Coverage.Carries task.phase entry) : False := by
  unfold Control.scrubContext at vis
  rw [found] at vis
  rcases carry with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq, bind, Option.bind] at vis

theorem scrub_callValue {s : KernelState} {ctx : ThreadContext}
    (vis : Control.scrubContext s = some ctx) :
    Contracts.Attempt.callValue s pid1 = some (ctx.get .rax) := by
  unfold Control.scrubContext at vis
  unfold Contracts.Attempt.callValue
  cases found : s.external.task? pid1 with
  | none => simp [found] at vis
  | some task =>
    simp only [found, bind, Option.bind] at vis ⊢
    cases phase : task.phase <;> simp [phase, guard] at vis ⊢
    · split at vis <;> simp_all [pure]
    · simp_all [pure]

theorem value_not_carries {s : KernelState} {v : BitVec 64}
    (value : Contracts.Attempt.callValue s pid1 = some v) {task : Task}
    (found : s.external.task? pid1 = some task) {entry : SyscallEntry}
    (carry : Coverage.Carries task.phase entry) : False := by
  unfold Contracts.Attempt.callValue at value
  rw [found] at value
  rcases carry with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq, bind, Option.bind] at value

/-! ### Numbers -/

theorem tidV_ne_zero {tid : Tid} (lo : 1 < tid.val) (hi : tid.val < pidMaxLimit) : tidV tid ≠ 0 := by
  intro eq
  have := congrArg BitVec.toNat eq
  unfold pidMaxLimit at hi
  simp [tidV, Nat.mod_eq_of_lt (show tid.val < 2^64 by omega)] at this
  omega

theorem tidV_toNat {tid : Tid} (hi : tid.val < pidMaxLimit) : (tidV tid).toNat = tid.val := by
  unfold pidMaxLimit at hi
  simp [tidV, Nat.mod_eq_of_lt (show tid.val < 2^64 by omega)]

theorem tidV_msb {tid : Tid} (hi : tid.val < pidMaxLimit) : (tidV tid).msb = false := by
  rw [BitVec.msb_eq_decide, tidV_toNat hi]
  unfold pidMaxLimit at hi
  simp
  omega

/-- A positive register value read as a fork result names itself. -/
theorem tidV_of_result {x : BitVec 64} (pos : 0 < x.toInt) : tidV ⟨x.toInt.toNat⟩ = x := by
  rw [BitVec.toInt_eq_toNat_cond] at pos ⊢
  split
  · apply BitVec.eq_of_toNat_eq
    simp [tidV]
  · rename_i big
    exfalso
    simp only [big, ↓reduceIte] at pos
    have := x.isLt
    omega

end ProvableZdr.Gate.Proof.Sub.MTruncate
