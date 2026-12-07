import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedHand

/-! # The decoder walk

`SrcInv`: at every reachable state, PID 1's visible context satisfies the clause of `table` at its
PC. The clauses read registers and flags only (a step of another task keeps PID 1's context, not
its memory); what the decoder keeps in memory comes from the rows of `DecodedRows`, read at the
state of the step (`Invariant` and `SourceFacts` there) and at the anchor's source (`SrcInv` of an
earlier state of the history). The walk:
* `gate_phase`'s length check (`0x402f12`, `0x402f18`): `len ≤ 0x3000` into the `Dec.len` store;
* `tstr` / `bstr_max` after `head` returns: `rdx = len ≤ 0x3000`, `pos + n ≤ rdx` from the two
  overflow checks, then the slice `buf + pos` with `buf = 0x44e040` from `Dec.buf`;
* `gate_phase`'s three uses: the result pointer non-zero (`test`/`je`) and, for the keys, the
  stored length equal to 11 or 8 (`cmp`/`jne`), so the key lies in the slice. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace DecProv
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept WriteCensus

/-! ## Clauses -/

def rv (c : ThreadContext) (r : X86.Syntax.Reg) : Nat := (c.get r).toNat

/-- The carry flag of a context. -/
def cf (c : ThreadContext) : Bool := (StatusFlags.ofRFLAGS c.RFLAGS).CF

/-- The zero flag of a context. -/
def zf (c : ThreadContext) : Bool := (StatusFlags.ofRFLAGS c.RFLAGS).ZF

abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem rv_ctxOf (s : KernelState) (r : X86.Syntax.Reg) :
    rv (ctxOf s) r = (s.regValue r).toNat := by
  cases r <;> rfl

theorem get_ctxOf (s : KernelState) (r : X86.Syntax.Reg) : (ctxOf s).get r = s.regValue r := by
  cases r <;> rfl

theorem cf_ctxOf (s : KernelState) : cf (ctxOf s) = (StatusFlags.ofRFLAGS s.RFLAGS).CF := rfl

theorem zf_ctxOf (s : KernelState) : zf (ctxOf s) = (StatusFlags.ofRFLAGS s.RFLAGS).ZF := rfl

/-- The clause shapes. -/
inductive Cl
  | le (r : X86.Syntax.Reg) (k : Nat)
  | cfLe
  | mov
  | addc
  | sum
  | cmpd
  | fit
  | base
  | req (r : X86.Syntax.Reg) (n : Nat)
  | reqR (r q : X86.Syntax.Reg)
  | nz (r : X86.Syntax.Reg)
  | zfNz (r : X86.Syntax.Reg)
  | zfReq (r : X86.Syntax.Reg) (n : Nat)
  deriving DecidableEq

def Cl.Fact : Cl → ThreadContext → Prop
  | .le r k, c => rv c r ≤ k
  | .cfLe, c => cf c = true → rv c .rax ≤ 0x3000
  | .mov, c => rv c .rdx ≤ 0x3000 ∧ rv c .rsi = rv c .rdi
  | .addc, c => rv c .rdx ≤ 0x3000 ∧ (cf c = false → rv c .rsi = rv c .rdi + rv c .rax)
  | .sum, c => rv c .rdx ≤ 0x3000 ∧ rv c .rsi = rv c .rdi + rv c .rax
  | .cmpd, c => (cf c = true ∨ zf c = true) → rv c .rdi + rv c .rax ≤ 0x3000
  | .fit, c => rv c .rdi + rv c .rax ≤ 0x3000
  | .base, c => rv c .r8 = 0x44e040 ∧ rv c .rdi + rv c .rax ≤ 0x3000
  | .req r n, c => InRequest (rv c r) n
  | .reqR r q, c => InRequest (rv c r) (rv c q)
  | .nz r, c => rv c r ≠ 0
  | .zfNz r, c => zf c = false → rv c r ≠ 0
  | .zfReq r n, c => zf c = true → InRequest (rv c r) n

/-- The registers a register-only clause reads. -/
def Cl.regs : Cl → List X86.Syntax.Reg
  | .le r _ => [r]
  | .mov => [.rdx, .rsi, .rdi]
  | .sum => [.rdx, .rsi, .rdi, .rax]
  | .fit => [.rdi, .rax]
  | .base => [.r8, .rdi, .rax]
  | .req r _ => [r]
  | .reqR r q => [r, q]
  | .nz r => [r]
  | _ => []

/-- The register-only clauses. -/
def Cl.plain : Cl → Bool
  | .cfLe | .addc | .cmpd | .zfNz _ | .zfReq _ _ => false
  | _ => true

theorem Cl.congr {cl : Cl} (p : cl.plain = true) {c c' : ThreadContext}
    (same : ∀ r ∈ cl.regs, c'.get r = c.get r) (f : cl.Fact c) : cl.Fact c' := by
  cases cl with
  | le r k =>
    simp only [Cl.Fact, rv] at *; rw [same r (by simp [Cl.regs])]; exact f
  | mov =>
    simp only [Cl.Fact, rv] at *
    rw [same .rdx (by simp [Cl.regs]), same .rsi (by simp [Cl.regs]),
      same .rdi (by simp [Cl.regs])]; exact f
  | sum =>
    simp only [Cl.Fact, rv] at *
    rw [same .rdx (by simp [Cl.regs]), same .rsi (by simp [Cl.regs]),
      same .rdi (by simp [Cl.regs]), same .rax (by simp [Cl.regs])]; exact f
  | fit =>
    simp only [Cl.Fact, rv] at *
    rw [same .rdi (by simp [Cl.regs]), same .rax (by simp [Cl.regs])]; exact f
  | base =>
    simp only [Cl.Fact, rv] at *
    rw [same .r8 (by simp [Cl.regs]), same .rdi (by simp [Cl.regs]),
      same .rax (by simp [Cl.regs])]; exact f
  | req r n =>
    simp only [Cl.Fact, rv] at *; rw [same r (by simp [Cl.regs])]; exact f
  | reqR r q =>
    simp only [Cl.Fact, rv] at *
    rw [same r (by simp [Cl.regs]), same q (by simp [Cl.regs])]; exact f
  | nz r =>
    simp only [Cl.Fact, rv] at *; rw [same r (by simp [Cl.regs])]; exact f
  | cfLe | addc | cmpd | zfNz _ | zfReq _ _ => simp [Cl.plain] at p

/-! ## The walk table -/

/-- The clause at each PC of the walk. -/
def table : List (Nat × Cl) := [
  -- `gate_phase`'s length check
  (0x402f18, .cfLe), (0x402f1e, .le .rax 0x3000), (0x402f26, .le .rax 0x3000),
  -- the key "Attestation" (`tstr` at `0x402f84`)
  (0x402f94, .zfNz .rax), (0x402f9a, .nz .rax), (0x402fa3, .zfReq .rax 11),
  (0x402fa9, .req .rax 11), (0x402fac, .req .rax 11), (0x402fb6, .req .rax 11),
  -- the key "document" (`tstr` at `0x403005`)
  (0x403015, .zfNz .rax), (0x40301b, .nz .rax), (0x403024, .zfReq .rax 8),
  (0x40302a, .req .rax 8), (0x403034, .req .rax 8),
  -- the document (`bstr_max` at `0x40304d`) to memcpy's CALL
  (0x40305d, .zfNz .rsi), (0x403063, .nz .rsi), (0x40306b, .nz .rsi), (0x403073, .nz .rsi),
  (0x403079, .nz .rsi), (0x403081, .reqR .rsi .rax), (0x403084, .reqR .rsi .r14),
  (0x40308a, .reqR .rsi .r14), (0x403090, .reqR .rsi .r14), (0x403097, .reqR .rsi .r14),
  (0x40309a, .reqR .rsi .rdx),
  -- `tstr` after `head`
  (0x406098, .le .rdx 0x3000), (0x40609c, .le .rdx 0x3000), (0x40609f, .le .rdx 0x3000),
  (0x4060a2, .le .rdx 0x3000), (0x4060a5, .le .rdx 0x3000), (0x4060be, .le .rdx 0x3000),
  (0x4060c1, .mov), (0x4060c4, .addc), (0x4060ca, .sum), (0x4060cd, .cmpd), (0x4060d3, .fit),
  (0x4060d6, .base),
  -- `bstr_max` after `head`
  (0x406364, .le .rdx 0x3000), (0x406368, .le .rdx 0x3000), (0x40636b, .le .rdx 0x3000),
  (0x40636e, .le .rdx 0x3000), (0x406371, .le .rdx 0x3000), (0x406379, .le .rdx 0x3000),
  (0x40637c, .mov), (0x40637f, .addc), (0x406381, .sum), (0x406384, .cmpd), (0x406386, .fit),
  (0x406389, .reqR .rdi .rax), (0x40638d, .reqR .rdi .rax)]

/-- The PCs of `table`. -/
def zone : List Nat := [
  0x402f18, 0x402f1e, 0x402f26, 0x402f94, 0x402f9a, 0x402fa3, 0x402fa9, 0x402fac, 0x402fb6,
  0x403015, 0x40301b, 0x403024, 0x40302a, 0x403034, 0x40305d, 0x403063, 0x40306b, 0x403073,
  0x403079, 0x403081, 0x403084, 0x40308a, 0x403090, 0x403097, 0x40309a,
  0x406098, 0x40609c, 0x40609f, 0x4060a2, 0x4060a5, 0x4060be, 0x4060c1, 0x4060c4, 0x4060ca,
  0x4060cd, 0x4060d3, 0x4060d6,
  0x406364, 0x406368, 0x40636b, 0x40636e, 0x406371, 0x406379, 0x40637c, 0x40637f, 0x406381,
  0x406384, 0x406386, 0x406389, 0x40638d]

theorem zone_eq : table.map Prod.fst = zone := by decide

def Clause (pc : Nat) (ctx : ThreadContext) : Prop :=
  match table.lookup pc with
  | none => True
  | some cl => cl.Fact ctx

def SrcInv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Clause ctx.RIP.toNat ctx

/-- `SrcInv` at the source of every edge of the history. -/
abbrev Before (h : List Edge) : Prop := ∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before

/-- One step from the source `a` keeps the clauses. -/
def StepOkS (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → Before h →
    Clause a (ctxOf s) → Clause u.RIP.toNat (ctxOf u)

theorem source {ctx : ThreadContext} {a : Nat} {cl : Cl} (look : table.lookup a = some cl)
    (c : Clause a ctx) : cl.Fact ctx := by
  unfold Clause at c
  rw [look] at c
  exact c

theorem land {u : KernelState} {n : Nat} {cl : Cl} (rip : u.RIP.toNat = n)
    (look : table.lookup n = some cl) (fact : cl.Fact (ctxOf u)) :
    Clause u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [rip, look]
  exact fact

theorem noneC {n : Nat} (look : table.lookup n = none := by decide) (c : ThreadContext) :
    Clause n c := by
  unfold Clause
  rw [look]
  trivial

theorem someC {n : Nat} {cl : Cl} (look : table.lookup n = some cl) {c : ThreadContext}
    (fact : cl.Fact c) : Clause n c := by
  unfold Clause
  rw [look]
  exact fact

/-- `SrcInv` at a selected state gives the clause of its own context. -/
theorem clause_of {s : KernelState} (held : SrcInv s) (sel : Control.selected s) :
    Clause s.RIP.toNat (ctxOf s) :=
  held (ctxOf s) (Control.activeContext sel.1 sel.2)

/-- The clause at a selected source of an earlier edge. -/
theorem clause_before {h : List Edge} (before : Before h) {pre x tail}
    (split : h = pre ++ x :: tail) (sel : Control.selected x.before) :
    Clause x.before.RIP.toNat (ctxOf x.before) :=
  clause_of (before split) sel

/-- `Before` for a prefix of the history. -/
theorem Before.prefix {h : List Edge} (before : Before h) {pre x tail}
    (split : h = pre ++ x :: tail) : Before pre := by
  intro p y t eq
  exact before (pre := p) (tail := t ++ x :: tail) (by simp [split, eq])

/-! ## Successors -/

theorem mem_of_lookup {α : Type} {l : List (Nat × α)} {n : Nat} {x : α}
    (look : l.lookup n = some x) : (n, x) ∈ l := by
  induction l with
  | nil => simp at look
  | cons y l ih =>
    obtain ⟨m, c⟩ := y
    rw [List.lookup_cons] at look
    split at look
    · rename_i eq
      cases look
      rw [beq_iff_eq] at eq
      subst eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih look)

theorem bv_of {x : BitVec 64} {n : Nat} (e : x.toNat = n) (lt : n < 2 ^ 64 := by decide) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [e]
  simp [Nat.mod_eq_of_lt lt]

/-- The one successor of each source that is not a conditional jump. -/
def nexts : List (Nat × Nat) := [
  (0x402f12, 0x402f18), (0x402f1e, 0x402f26), (0x402f91, 0x402f94), (0x402f9a, 0x402fa3),
  (0x402fa9, 0x402fac), (0x402fac, 0x402fb6), (0x403012, 0x403015), (0x40301b, 0x403024),
  (0x40302a, 0x403034), (0x40305a, 0x40305d), (0x403063, 0x40306b), (0x40306b, 0x403073),
  (0x403079, 0x403081), (0x403081, 0x403084), (0x403084, 0x40308a), (0x403090, 0x403097),
  (0x403097, 0x40309a),
  (0x406094, 0x406098), (0x406098, 0x40609c), (0x40609c, 0x40609f), (0x40609f, 0x4060a2),
  (0x4060a2, 0x4060a5), (0x4060be, 0x4060c1), (0x4060c1, 0x4060c4), (0x4060ca, 0x4060cd),
  (0x4060d3, 0x4060d6),
  (0x406360, 0x406364), (0x406364, 0x406368), (0x406368, 0x40636b), (0x40636b, 0x40636e),
  (0x40636e, 0x406371), (0x406379, 0x40637c), (0x40637c, 0x40637f), (0x406381, 0x406384),
  (0x406386, 0x406389), (0x406389, 0x40638d)]

def succIs (n : Nat) (k : StepKind) : Bool :=
  match k with
  | .ord _ (.fall x) => x.toNat == n
  | _ => false

def nextOK (p : BitVec 64 × StepKind) : Bool :=
  match nexts.lookup p.1.toNat with
  | none => true
  | some n => succIs n p.2

set_option maxRecDepth 65536 in
theorem nexts_ok : All.allEntries.all nextOK = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem nexts_reached : nexts.all (fun p => ReleasePC.reached p.1) = true := by decide +kernel

/-- The successor of a source of `nexts`, from the census. -/
theorem next_of {a n : Nat} (look : nexts.lookup a = some n) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP.toNat = a)
    (step : Engine.step P s (.run i) = .next u es) : u.RIP.toNat = n := by
  have reach : ReleasePC.reached s.RIP.toNat = true := by
    have m : (a, n) ∈ nexts := mem_of_lookup look
    have r : ReleasePC.reached (a, n).1 = true := List.all_eq_true.mp nexts_reached _ m
    rw [pc]
    exact r
  obtain ⟨kind, kmem, specFn⟩ := All.stepSpec_of_reached reach
  have spec := specFn inv active rfl step
  have c := List.all_eq_true.mp nexts_ok _ kmem
  simp only [nextOK, pc, look] at c
  cases kind with
  | sys => simp [succIs] at c
  | ord se np =>
    obtain ⟨_, _, next⟩ := spec
    cases np with
    | fall x => simp only [succIs, beq_iff_eq] at c; rw [next.1]; exact c
    | _ => simp [succIs] at c

/-- A step into a clause established by the step itself. -/
theorem valS {a n : Nat} {cl' : Cl} (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some cl' := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → Before h →
      Clause a (ctxOf s) → cl'.Fact (ctxOf u)) : StepOkS a :=
  fun inv sf active step pc before c =>
    land (next_of nx inv active pc step) lookN (move inv sf active step pc before c)

/-- The instruction at `a` assigns no `r` (its register row). -/
def keeps (a : Nat) (r : X86.Syntax.Reg) : Bool :=
  match regsAt a with
  | some rs => !rs.contains r
  | none => false

theorem kept {a : Nat} {r : X86.Syntax.Reg} (k : keeps a r = true) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP.toNat = a)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue r = s.regValue r := by
  cases e : regsAt a with
  | none => unfold keeps at k; rw [e] at k; cases k
  | some rs =>
    have k' : (!rs.contains r) = true := by unfold keeps at k; rw [e] at k; exact k
    exact regSpec_of_regsAt e inv active pc step r fun m => by
      simp at k'
      exact k' m

/-- The clause at `a` and at `n` is the same register-only clause, whose registers `a` keeps. -/
def keepOK (a n : Nat) : Bool :=
  match table.lookup a, table.lookup n with
  | some cl, some cl' => cl == cl' && cl.plain && cl.regs.all (keeps a)
  | _, _ => false

/-- An instruction that keeps the registers of a register-only clause. -/
theorem keepS (a n : Nat) (ok : keepOK a n = true := by decide +kernel)
    (nx : nexts.lookup a = some n := by decide) : StepOkS a := by
  intro h s w i u es inv _ active step pc _ c
  cases la : table.lookup a with
  | none => simp [keepOK, la] at ok
  | some cl =>
    cases ln : table.lookup n with
    | none => simp [keepOK, la, ln] at ok
    | some cl' =>
      simp only [keepOK, la, ln, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
      obtain ⟨⟨same, plain⟩, regs⟩ := ok
      subst same
      refine land (next_of nx inv active pc step) ln
        (Cl.congr plain (c := ctxOf s) ?_ (source la c))
      intro r mem
      rw [get_ctxOf, get_ctxOf]
      exact kept (regs r mem) inv active pc step

/-- A census step at `a` (a gate-function row) into the clause `cl'`, from its effect. -/
theorem gateS (row : GateEffectSite) {a n : Nat} {cl' : Cl}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some cl' := by decide) (lt : a < 2 ^ 64 := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → Before h →
      Clause a (ctxOf s) → (row.effect (attemptState s i.bits)).Holds s u →
      cl'.Fact (ctxOf u)) : StepOkS a :=
  valS nx lookN fun inv sf active step pc before c =>
    move inv sf active step pc before c
      (PhaseSrc.effectAt row inv active step ((bv_of pc lt).trans pcEq.symm))

/-- A census step at `a` (a `gate_phase` row) into the clause `cl'`, from its effect. -/
theorem fastS (row : FastEffectSite) {a n : Nat} {cl' : Cl}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some cl' := by decide) (lt : a < 2 ^ 64 := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → Before h →
      Clause a (ctxOf s) → (row.effect (attemptState s i.bits)).Holds s u →
      cl'.Fact (ctxOf u)) : StepOkS a :=
  valS nx lookN fun inv sf active step pc before c =>
    move inv sf active step pc before c
      (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1

/-! ## Conditional jumps -/

theorem reg_of_gpr {s u : KernelState} (g : u.GPR = s.GPR) (r : X86.Syntax.Reg) :
    u.regValue r = s.regValue r := by
  unfold X86.State.regValue; simp only [g]

/-- A conditional jump at `a` to `t` (taken) or `n` (fall-through) that keeps the registers. -/
theorem jccS {a t n : Nat} {cc : BitVec 4}
    (move : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = a →
      Engine.step P s (.run i) = .next u es → u.GPR = s.GPR ∧
        u.RIP.toNat = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then t else n)
    (onT : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = true → (∀ r, c'.get r = c.get r) → Clause t c')
    (onF : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = false → (∀ r, c'.get r = c.get r) →
      Clause n c') : StepOkS a := by
  intro h s w i u es inv _ active step pc _ c
  obtain ⟨gpr, rip⟩ := move inv active pc step
  have same : ∀ r, (ctxOf u).get r = (ctxOf s).get r := by
    intro r
    rw [get_ctxOf, get_ctxOf]
    exact reg_of_gpr gpr r
  cases cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true =>
    rw [cond] at rip
    simp only [ite_true] at rip
    rw [rip]
    exact onT _ _ c cond same
  | false =>
    rw [cond] at rip
    simp only [Bool.false_eq_true, ite_false] at rip
    rw [rip]
    exact onF _ _ c cond same

theorem jcc_core {a t n len : Nat} {s u : KernelState} {cc : BitVec 4}
    {T : BitVec 64 → BitVec 64} (ip : s.RIP = BitVec.ofNat 64 a)
    (rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then T s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 len))
    (tgt : (T (BitVec.ofNat 64 a)).toNat = t)
    (fall : (BitVec.add (BitVec.ofNat 64 a) (BitVec.ofNat 64 len)).toNat = n) :
    u.RIP.toNat = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then t else n := by
  rw [ip] at rip
  cases cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true => rw [cond] at rip; simp only [ite_true] at rip ⊢; rw [rip, tgt]
  | false => rw [cond] at rip; simp only [Bool.false_eq_true, ite_false] at rip ⊢; rw [rip, fall]

/-- A `jcc rel8` at `a`. -/
theorem jcc8S {a t n : Nat} (cc : BitVec 4) (d : BitVec 8)
    (checked : (JumpForm.jcc8 cc d).check (BitVec.ofNat 64 a) = true := by decide +kernel)
    (tgt : ((JumpForm.jcc8 cc d).target (BitVec.ofNat 64 a)).toNat = t := by decide +kernel)
    (fall : (BitVec.add (BitVec.ofNat 64 a) (BitVec.ofNat 64 2)).toNat = n := by decide +kernel)
    (text : 0x400000 ≤ a ∧ a < 0x407000 := by decide)
    (onT : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = true → (∀ r, c'.get r = c.get r) → Clause t c')
    (onF : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = false → (∀ r, c'.get r = c.get r) →
      Clause n c') : StepOkS a :=
  jccS (fun {_ s _ _ u _} inv active pc step => by
    have ip : s.RIP = BitVec.ofNat 64 a := bv_of pc (by omega)
    obtain ⟨_, _, gpr, rip⟩ := JumpForm.step_exact (.jcc8 cc d) inv.endpoint.refined.machine active
      (by rw [pc]; exact text.1) (by rw [pc]; exact text.2) (by rw [ip]; exact checked) step
    have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
        then (JumpForm.jcc8 cc d).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 2) := rip
    exact ⟨gpr, jcc_core (T := fun x => (JumpForm.jcc8 cc d).target x) ip rip' tgt fall⟩) onT onF

/-- A `jcc rel32` at `a`. -/
theorem jcc32S {a t n : Nat} (cc : BitVec 4) (d : BitVec 32)
    (checked : (JumpForm.jcc32 cc d).check (BitVec.ofNat 64 a) = true := by decide +kernel)
    (tgt : ((JumpForm.jcc32 cc d).target (BitVec.ofNat 64 a)).toNat = t := by decide +kernel)
    (fall : (BitVec.add (BitVec.ofNat 64 a) (BitVec.ofNat 64 6)).toNat = n := by decide +kernel)
    (text : 0x400000 ≤ a ∧ a < 0x407000 := by decide)
    (onT : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = true → (∀ r, c'.get r = c.get r) → Clause t c')
    (onF : ∀ c c' : ThreadContext, Clause a c →
      condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = false → (∀ r, c'.get r = c.get r) →
      Clause n c') : StepOkS a :=
  jccS (fun {_ s _ _ u _} inv active pc step => by
    have ip : s.RIP = BitVec.ofNat 64 a := bv_of pc (by omega)
    obtain ⟨_, _, gpr, rip⟩ := JumpForm.step_exact (.jcc32 cc d) inv.endpoint.refined.machine active
      (by rw [pc]; exact text.1) (by rw [pc]; exact text.2) (by rw [ip]; exact checked) step
    have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
        then (JumpForm.jcc32 cc d).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 6) := rip
    exact ⟨gpr, jcc_core (T := fun x => (JumpForm.jcc32 cc d).target x) ip rip' tgt fall⟩) onT onF

end DecProv
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
