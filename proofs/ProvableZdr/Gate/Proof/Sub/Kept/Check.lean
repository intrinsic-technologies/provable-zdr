import ProvableZdr.Gate.Proof.Sub.Kept.Static
import ProvableZdr.Gate.Proof.Sub.Kept.Regs
import ProvableZdr.Gate.Census.Prov.PointerFrame

/-! # The closure check of a "kept since" row

`Row.closed : Bool` is evaluated by `decide +kernel`. It walks the measured tables once per live
span: `Census.Prov.successors` for the edges into the span and the registers of the instructions
in it, `ReleasePC.cryptoCalls` for the crypto calls, `WriteCensus.All.allEntries` for the stores.
The lemmas below only unpack `closed = true`; what each check means for a step is in
`Sub/Kept/Engine.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov WriteCensus

namespace Sub.Kept

/-- The PC lies in the span's interval. -/
def Span.has (p : Span) (pc : Nat) : Bool := decide (p.lo ≤ pc) && decide (pc ≤ p.hi)

/-- Some span of the list has the PC and a chain that is a prefix of `k`. -/
def covers (l : List Span) (pc : Nat) (k : List Nat) : Bool :=
  l.any fun p => p.has pc && p.chain.isPrefixOf k

/-- The position `(pc, k)` is live, an anchor, or dead. -/
def Row.cov (r : Row) (pc : Nat) (k : List Nat) : Bool :=
  covers r.live pc k || covers r.anchors pc k || covers r.dead pc k

/-- The RET instructions of the function entered at `fn`. -/
def retsOf (fn : Nat) : List Nat :=
  successors.filterMap fun p =>
    match p.2 with
    | .ret => if fnOf p.1 = fn then some p.1 else none
    | _ => none

/-- The edges of the instruction at `q` into the live span `p` start at covered positions. -/
def edgeOK (r : Row) (p : Span) (q : Nat) : Flow → Bool
  | .next ts => !(ts.any p.has) || r.cov q p.chain
  | .syscall cont => !(p.has cont) || r.cov q p.chain
  | .call target cont =>
      (!(p.has target) ||
        match p.chain with
        | [] => r.cov q []
        | c :: k => c != q || r.cov q k) &&
      (!(p.has cont) || (retsOf target).all fun x => r.cov x (q :: p.chain))
  | .ret => true
  | .invalid => true

/-- The registers a crypto call keeps. -/
def calleeSaved : List X86.Syntax.Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp]

/-- The registers a SYSCALL assigns, from its issue to its completion. -/
def sysAssigned : List X86.Syntax.Reg := [.rax, .rcx, .r11]

/-- The instruction at `pc` assigns no register of the row. -/
def regsOK (r : Row) (pc : Nat) : Bool :=
  r.regs.isEmpty ||
    match regsAt pc with
    | some l => r.regs.all fun x => !l.contains x
    | none => false

/-- The instruction at the live PC `q` keeps the row's registers. -/
def srcOK (r : Row) (q : Nat) : Flow → Bool
  | .syscall _ => r.regs.all fun x => !sysAssigned.contains x
  | .invalid => false
  | _ => regsOK r q

/-- A crypto call `(site, target, continuation)`: a return into the live span comes from a
covered CALL or is an anchor (`returns`), and a live CALL keeps the registers and has the bytes
above the callee's stack. -/
def cryptoOK (r : Row) (p : Span) (row : Nat × Nat × Nat) : Bool :=
  (!(p.has row.2.2) || r.cov row.1 p.chain || covers r.returns row.1 p.chain) &&
  (!(p.has row.1) ||
    (r.regs.all (fun x => calleeSaved.contains x) &&
      match Sub.Pid1Stack.rspRange row.1 with
      | some (_, hi) => r.bytes.all fun b => decide (hi ≤ b.1 + 8)
      | none => false))

/-- Every byte interval of the row misses `[lo, hi)`. -/
def missesAll (r : Row) (lo hi : Nat) : Bool :=
  r.bytes.all fun b => decide (hi ≤ b.1) || decide (b.2 ≤ lo)

/-- An object misses the bytes: it has a fixed address, or it starts at the `%rsp` of a live
CALL, which `rspRange` of that CALL bounds. -/
def boundOK (r : Row) (obj : ObjectBound) : Bool :=
  match obj.start.base, obj.start.offset with
  | .constant c, .ofNat o => missesAll r (c + o) (c + o + obj.capacity)
  | .phase, .ofNat o => missesAll r (Control.phaseSP + o) (Control.phaseSP + o + obj.capacity)
  | .argument _ callPC reg, .ofNat o =>
      decide (reg = .rsp) &&
        match Sub.Pid1Stack.rspRange callPC with
        | some (lo, hi) => missesAll r (lo + o) (hi + o + obj.capacity)
        | none => false
  | _, _ => false

/-- The object of a pointer store misses the bytes. -/
def objectOK (r : Row) (alt : PointerAlternative) : Bool := boundOK r alt.object

/-- A pointer store of the provenance table whose objects all miss the bytes. -/
def tableOK (r : Row) (pc : Nat) : Bool :=
  pointerStorePCs.contains pc &&
    match pointerStoreAt pc with
    | some site => site.alternatives.all (objectOK r)
    | none => false

/-- Every case of the table at `pc` bounds the store `wk` by an object that misses the bytes
(the fixed stores and the session block). -/
def casesOK (r : Row) (pc : Nat) (wk : WriteKind) : Bool :=
  (casesAt pc).all fun c => c.stores.any fun p => decide (p.1 = wk) && boundOK r p.2

/-- A constant-origin value range, moved by `disp` and widened by `w`, misses the bytes and does
not wrap. -/
def rangeOK (r : Row) (disp : BitVec 64) (w : Nat) (rg : Range) : Bool :=
  match rg.origin with
  | .base (.constant k) =>
      decide (0 ≤ (k : Int) + rg.lower) &&
        decide (((k : Int) + rg.upper).toNat + disp.toNat + w ≤ 2 ^ 64) &&
        missesAll r (((k : Int) + rg.lower).toNat + disp.toNat)
          (((k : Int) + rg.upper).toNat + disp.toNat + w)
  | _ => false

/-- Every case of the table at `pc` fixes the base register of the store `reg + disp` to constant
ranges whose stores miss the bytes. -/
def valuesOK (r : Row) (pc : Nat) (reg : Fin 16) (disp : BitVec 64) (w : Nat) : Bool :=
  (casesAt pc).all fun c => c.values.any fun f =>
    (match f.destination with
     | .reg x => decide (x.fin = reg)
     | .spill _ => false) && f.alternatives.all (rangeOK r disp w)

/-- The store of the instruction at `pc` misses the bytes. -/
def writeOK (r : Row) (pc : Nat) : WriteKind → Bool
  | .none => true
  | .const a w => decide (a.toNat + w ≤ 2 ^ 64) && missesAll r a.toNat (a.toNat + w)
  | .push | .call _ =>
      match Sub.Pid1Stack.rspRange pc with
      | some (lo, hi) => decide (8 ≤ lo) && missesAll r (lo - 8) hi
      | none => false
  | .regDisp reg disp w =>
      if reg = 4 then
        match Sub.Pid1Stack.rspRange pc with
        | some (lo, hi) => decide (hi + disp.toNat + w ≤ 2 ^ 64) &&
            missesAll r (lo + disp.toNat) (hi + disp.toNat + w)
        | none => false
      else tableOK r pc || casesOK r pc (.regDisp reg disp w) || valuesOK r pc reg disp w
  | .regIdx b i sc d w => tableOK r pc || casesOK r pc (.regIdx b i sc d w)
  | .rep w => tableOK r pc || casesOK r pc (.rep w)

/-- The span lies in the gate text. -/
def spanOK (p : Span) : Bool := decide (0x400000 ≤ p.lo) && decide (p.hi < 0x407000)

/-- An anchor is neither a SYSCALL nor an unmeasured instruction. -/
def anchorFlow : Flow → Bool
  | .syscall _ => false
  | .invalid => false
  | _ => true

/-- The checks of one live span. -/
def liveOK (r : Row) (p : Span) : Bool :=
  spanOK p && !(p.has 0x400000) &&
  successors.all (fun row => edgeOK r p row.1 row.2 && (!(p.has row.1) || srcOK r row.1 row.2)) &&
  ReleasePC.cryptoCalls.all (cryptoOK r p) &&
  WriteCensus.All.allEntries.all (fun row =>
    !(p.has row.1.toNat) || (r.byHand.contains row.1.toNat || writeOK r row.1.toNat row.2))

/-- The checks of one anchor span. -/
def anchorOK (a : Span) : Bool :=
  spanOK a && successors.all (fun row => !(a.has row.1) || anchorFlow row.2) &&
  ReleasePC.cryptoCalls.all (fun row => !(a.has row.1))

/-- The closure check of a row. -/
def Row.closed (r : Row) : Bool :=
  r.bytes.all (fun b => decide (0x408000 ≤ b.1) && decide (b.2 ≤ 0x554728)) &&
  r.live.all (liveOK r) && r.anchors.all anchorOK

/-! ## Unpacking -/

theorem Span.has_iff {p : Span} {pc : Nat} : p.has pc = true ↔ p.lo ≤ pc ∧ pc ≤ p.hi := by
  simp [Span.has]

theorem imp_of_not_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> simp_all

theorem covers_sound {l : List Span} {pc : Nat} {k K : List Nat} (c : covers l pc k = true)
    (pre : k <+: K) : ∃ p ∈ l, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain <+: K := by
  obtain ⟨p, mem, ok⟩ := List.any_eq_true.mp c
  rw [Bool.and_eq_true, Span.has_iff, List.isPrefixOf_iff_prefix] at ok
  exact ⟨p, mem, ok.1.1, ok.1.2, ok.2.trans pre⟩

/-- A covered position lies in a live, anchor or dead span. -/
theorem Row.cov_sound {r : Row} {pc : Nat} {k K : List Nat} (c : r.cov pc k = true)
    (pre : k <+: K) :
    (∃ p ∈ r.live, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain <+: K) ∨
      (∃ p ∈ r.anchors, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain <+: K) ∨
      ∃ p ∈ r.dead, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain <+: K := by
  unfold Row.cov at c
  rw [Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with (c | c) | c
  · exact .inl (covers_sound c pre)
  · exact .inr (.inl (covers_sound c pre))
  · exact .inr (.inr (covers_sound c pre))

theorem Row.closed_live {r : Row} (c : r.closed = true) {p : Span} (mem : p ∈ r.live) :
    liveOK r p = true := by
  unfold Row.closed at c
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  exact List.all_eq_true.mp c.1.2 p mem

theorem Row.closed_anchor {r : Row} (c : r.closed = true) {a : Span} (mem : a ∈ r.anchors) :
    anchorOK a = true := by
  unfold Row.closed at c
  rw [Bool.and_eq_true] at c
  exact List.all_eq_true.mp c.2 a mem

/-- The row's bytes lie in PID 1's BSS. -/
theorem Row.closed_bytes {r : Row} (c : r.closed = true) {a : Nat} (q : r.Q a) :
    0x408000 ≤ a ∧ a < 0x554728 := by
  unfold Row.closed at c
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  obtain ⟨b, mem, lo, hi⟩ := q
  have ok := List.all_eq_true.mp c.1.1 b mem
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
  omega

theorem liveOK_parts {r : Row} {p : Span} (ok : liveOK r p = true) :
    spanOK p = true ∧ p.has 0x400000 = false ∧
    (∀ row ∈ successors, edgeOK r p row.1 row.2 = true ∧
      (p.has row.1 = true → srcOK r row.1 row.2 = true)) ∧
    (∀ row ∈ ReleasePC.cryptoCalls, cryptoOK r p row = true) ∧
    ∀ row ∈ WriteCensus.All.allEntries, p.has row.1.toNat = true →
      r.byHand.contains row.1.toNat = true ∨ writeOK r row.1.toNat row.2 = true := by
  unfold liveOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨sp, nb⟩, es⟩, cr⟩, wr⟩ := ok
  refine ⟨sp, by simpa using nb, fun row mem => ?_, List.all_eq_true.mp cr, fun row mem on => ?_⟩
  · have both := List.all_eq_true.mp es row mem
    rw [Bool.and_eq_true] at both
    exact ⟨both.1, imp_of_not_or both.2⟩
  · have one := imp_of_not_or (List.all_eq_true.mp wr row mem) on
    rwa [Bool.or_eq_true] at one

theorem spanOK_iff {p : Span} : spanOK p = true ↔ 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by
  simp [spanOK]

theorem anchorOK_parts {a : Span} (ok : anchorOK a = true) :
    spanOK a = true ∧ (∀ row ∈ successors, a.has row.1 = true → anchorFlow row.2 = true) ∧
    ∀ row ∈ ReleasePC.cryptoCalls, a.has row.1 = false := by
  unfold anchorOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨sp, fl⟩, cr⟩ := ok
  refine ⟨sp, fun row mem => imp_of_not_or (List.all_eq_true.mp fl row mem), fun row mem => ?_⟩
  simpa using List.all_eq_true.mp cr row mem

theorem missesAll_sound {r : Row} {lo hi a : Nat} (ok : missesAll r lo hi = true) (q : r.Q a) :
    ¬ (lo ≤ a ∧ a < hi) := by
  obtain ⟨b, mem, blo, bhi⟩ := q
  have one := List.all_eq_true.mp ok b mem
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at one
  omega

end Sub.Kept
end ProvableZdr.Gate.Proof
