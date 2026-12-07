import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.BootRows
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.NsmOpen
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Sites
import ProvableZdr.Gate.Proof.Pid1Prov.SavedSource
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F400510
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

/-! # PID 1's ledger along its boot path

The rows of `BootRows.lean` carry facts on PID 1's ledger and one register:

* `bootA`, `bootC`: the ledger is empty (at the marker `open` and at the NSM `open`);
* `bootR1`, `bootB`, `bootB2`: the marker `open` failed with an empty ledger, or returned `0` and
  slot 0 is the only one held (`Opened OneAt0`), in `rax`, then `r14`, then `rdi`;
* `bootR3`: the NSM `open` failed with an empty ledger, or returned `0` with the NSM device in slot
  0 alone (`Opened NsmOnly`);
* `bootDF`, `bootR5`: the NSM device is in slot 0 alone (at both sockets);
* `bootR4`, `bootE1` … `bootE5`: the socket failed with a negative 32-bit value and the NSM device
  alone, or returned `1` with the NSM device in slot 0 and nothing above slot 1 (`Sock`);
* `bootHB`: the NSM device alone, or the heartbeat's result in `al` is non-zero.

`boot_claims` proves them all by one induction on the history length: `Row.holds_of_regs` gives
the anchor step and the register values, `ledger_stays` the ledger at the anchor, and each
anchor (`AnchorOK`) establishes its row's fact from the facts of earlier rows. A retry `je` and
the two exits `ja`/`jne` take their flags from the compare before them (`own_back`); a RET after a
descriptor SYSCALL takes its value and ledger from the reply (`return_effect`).

The leaves: `socketWrapperOnlyNsm_of` (the socket call is issued with the NSM device alone) and
`pid1BootOpenSite_of` (an `open` with the marker's or the NSM device's flags is issued with slot 0
free). Both follow from descriptor agreement at each source in the history. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites ForkHistory
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-! ## The ledger facts -/

def Empty (L : Ledger) : Prop := ∀ n, L n = none

def OneAt0 (L : Ledger) : Prop := (L 0).isSome = true ∧ ∀ n, n ≠ 0 → L n = none

def NsmAt0 (L : Ledger) : Prop := ∃ g, L 0 = some g ∧ g.target = .driver (.nsm 2)

def NsmOnly (L : Ledger) : Prop := NsmAt0 L ∧ ∀ n, n ≠ 0 → L n = none

def NsmSock (L : Ledger) : Prop := NsmAt0 L ∧ ∀ n, n ≠ 0 → n ≠ 1 → L n = none

/-- An `open` failed with an empty ledger, or returned `0` with `P`. -/
def Opened (P : Ledger → Prop) (v : BitVec 64) (L : Ledger) : Prop :=
  (v.msb = true ∧ Empty L) ∨ (v = 0 ∧ P L)

/-- The socket failed with a negative 32-bit value, or returned `1`. -/
def Sock (v : BitVec 64) (L : Ledger) : Prop :=
  (v.msb = true ∧ (v.setWidth 32).msb = true ∧ NsmOnly L) ∨ (v = 1 ∧ NsmSock L)

theorem opened_empty {P : OpenFile → Prop} {v : BitVec 64} {L0 L1 : Ledger} (e : Empty L0)
    (a : Allocated P v L0 L1) :
    (v.msb = true ∧ Empty L1) ∨ (v = 0 ∧ ∃ g, L1 0 = some g ∧ P g ∧ ∀ n, n ≠ 0 → L1 n = none) := by
  rcases a with ⟨msb, _, same⟩ | ⟨fd, g, rfl, _, below, slot, pg, same⟩
  · exact .inl ⟨msb, fun n => (same n not_false).1 (e n)⟩
  · have fd0 : fd = 0 := by
      rcases Nat.eq_zero_or_pos fd with z | pos
      · exact z
      · exact absurd (e 0) (below 0 pos)
    subst fd0
    exact .inr ⟨rfl, g, slot, pg, fun n ne => (same n ne).1 (e n)⟩

theorem opened_one {v : BitVec 64} {L0 L1 : Ledger} (e : Empty L0)
    (a : Allocated (fun _ => True) v L0 L1) : Opened OneAt0 v L1 := by
  rcases opened_empty e a with ⟨msb, e1⟩ | ⟨rfl, g, slot, _, rest⟩
  · exact .inl ⟨msb, e1⟩
  · exact .inr ⟨rfl, by rw [slot]; rfl, rest⟩

theorem closed_empty {k : Nat} {v : BitVec 64} {L0 L1 : Ledger} (e : Empty L0)
    (c : Closed k v L0 L1) : Empty L1 := by
  rcases c with ⟨_, _, same⟩ | ⟨_, freed, same⟩
  · exact fun n => (same n not_false).1 (e n)
  · intro n
    by_cases nk : n = k
    · subst nk
      exact freed
    · exact (same n nk).1 (e n)

theorem closed_one {r v : BitVec 64} {L0 L1 : Ledger} (o : Opened OneAt0 r L0)
    (c : Closed (r.setWidth 32).toNat v L0 L1) : Empty L1 := by
  rcases o with ⟨_, e⟩ | ⟨rfl, some0, rest⟩
  · exact closed_empty e c
  · have k0 : ((0 : BitVec 64).setWidth 32).toNat = 0 := rfl
    rw [k0] at c
    rcases c with ⟨_, none0, _⟩ | ⟨_, freed, same⟩
    · rw [none0] at some0
      cases some0
    · intro n
      by_cases n0 : n = 0
      · subst n0
        exact freed
      · exact (same n n0).1 (rest n n0)

theorem nsmOnly_same {L0 L1 : Ledger} (o : NsmOnly L0) (same : Same (fun _ => False) L0 L1) :
    NsmOnly L1 := by
  obtain ⟨⟨g, slot, tg⟩, rest⟩ := o
  obtain ⟨f, slotF, _, kept⟩ := (same 0 not_false).2 g slot
  exact ⟨⟨f, slotF, nsm_kept kept tg⟩, fun n ne => (same n not_false).1 (rest n ne)⟩

theorem sock_alloc {P : OpenFile → Prop} {v : BitVec 64} {L0 L1 : Ledger} (o : NsmOnly L0)
    (a : Allocated P v L0 L1) : Sock v L1 := by
  obtain ⟨⟨g, slot, tg⟩, rest⟩ := o
  rcases a with ⟨msb, msb32, same⟩ | ⟨fd, g', rfl, free, below, _, _, same⟩
  · exact .inl ⟨msb, msb32, nsmOnly_same ⟨⟨g, slot, tg⟩, rest⟩ same⟩
  · have ne0 : fd ≠ 0 := by
      rintro rfl
      rw [slot] at free
      cases free
    have fd1 : fd = 1 := by
      rcases Nat.lt_or_ge 1 fd with gt | le
      · exact absurd (rest 1 (by decide)) (below 1 gt)
      · omega
    subst fd1
    have n01 : ¬ ((0 : Nat) = 1) := by decide
    obtain ⟨f, slotF, _, kept⟩ := (same 0 n01).2 g slot
    exact .inr ⟨rfl, ⟨f, slotF, nsm_kept kept tg⟩, fun n n0 n1 => (same n n1).1 (rest n n0)⟩

theorem closed_nsm {k : Nat} {v : BitVec 64} {L0 L1 : Ledger} (k0 : k ≠ 0) {g : OpenFile}
    (slot : L0 0 = some g) (tg : g.target = .driver (.nsm 2))
    (rest : ∀ n, n ≠ 0 → n ≠ k → L0 n = none) (c : Closed k v L0 L1) : NsmOnly L1 := by
  rcases c with ⟨_, freeK, same⟩ | ⟨_, freed, same⟩
  · obtain ⟨f, slotF, _, kept⟩ := (same 0 not_false).2 g slot
    refine ⟨⟨f, slotF, nsm_kept kept tg⟩, fun n n0 => (same n not_false).1 ?_⟩
    by_cases nk : n = k
    · subst nk
      exact freeK
    · exact rest n n0 nk
  · obtain ⟨f, slotF, _, kept⟩ := (same 0 (Ne.symm k0)).2 g slot
    refine ⟨⟨f, slotF, nsm_kept kept tg⟩, fun n n0 => ?_⟩
    by_cases nk : n = k
    · subst nk
      exact freed
    · exact (same n nk).1 (rest n n0 nk)

theorem closed_sock {r v : BitVec 64} {L0 L1 : Ledger} (o : Sock r L0)
    (c : Closed (r.setWidth 32).toNat v L0 L1) : NsmOnly L1 := by
  rcases o with ⟨_, msb32, ⟨⟨g, slot, tg⟩, rest⟩⟩ | ⟨rfl, ⟨g, slot, tg⟩, rest⟩
  · have k0 : (r.setWidth 32).toNat ≠ 0 := by
      intro z
      have zero : r.setWidth 32 = 0 := BitVec.eq_of_toNat_eq (by rw [z]; rfl)
      rw [zero] at msb32
      exact absurd msb32 (by decide)
    exact closed_nsm k0 slot tg (fun n n0 _ => rest n n0) c
  · have k1 : ((1 : BitVec 64).setWidth 32).toNat = 1 := rfl
    rw [k1] at c
    exact closed_nsm (by decide) slot tg rest c

/-! ## The rows and their facts -/

inductive BootRow
  | a | r1 | b | b2 | c | r3 | df | r4 | e1 | e2 | e3 | e4 | e5 | r5 | hb

def BootRow.row : BootRow → Row
  | .a => bootA | .r1 => bootR1 | .b => bootB | .b2 => bootB2 | .c => bootC | .r3 => bootR3
  | .df => bootDF | .r4 => bootR4 | .e1 => bootE1 | .e2 => bootE2 | .e3 => bootE3
  | .e4 => bootE4 | .e5 => bootE5 | .r5 => bootR5 | .hb => bootHB

def BootRow.claim : BootRow → Ledger → (X86.Syntax.Reg → BitVec 64) → Prop
  | .a, L, _ => Empty L
  | .r1, L, v => Opened OneAt0 (v .rax) L
  | .b, L, v => Opened OneAt0 (v .r14) L
  | .b2, L, v => Opened OneAt0 (v .rdi) L
  | .c, L, _ => Empty L
  | .r3, L, v => Opened NsmOnly (v .rax) L
  | .df, L, _ => NsmOnly L
  | .r4, L, v => Sock (v .rax) L
  | .e1, L, v => Sock (v .rbx) L
  | .e2, L, v => Sock (v .rdx) L
  | .e3, L, v => Sock (v .rdi) L
  | .e4, L, v => Sock (v .rbx) L
  | .e5, L, v => Sock (v .rdi) L
  | .r5, L, _ => NsmOnly L
  | .hb, L, v => NsmOnly L ∨ (v .rax).setWidth 8 ≠ 0

theorem BootRow.closed : ∀ k : BootRow, k.row.closed = true
  | .a => bootA_closed | .r1 => bootR1_closed | .b => bootB_closed | .b2 => bootB2_closed
  | .c => bootC_closed | .r3 => bootR3_closed | .df => bootDF_closed | .r4 => bootR4_closed
  | .e1 => bootE1_closed | .e2 => bootE2_closed | .e3 => bootE3_closed | .e4 => bootE4_closed
  | .e5 => bootE5_closed | .r5 => bootR5_closed | .hb => bootHB_closed

theorem BootRow.safe : ∀ k : BootRow, fdSafe (k.row.live ++ k.row.anchors) = true := by
  intro k
  cases k <;> decide +kernel

theorem BootRow.noHand (k : BootRow) : k.row.byHand = [] := by cases k <;> rfl

theorem BootRow.noBytes (k : BootRow) : k.row.bytes = [] := by cases k <;> rfl

theorem BootRow.noDead (k : BootRow) : k.row.dead = [] := by cases k <;> rfl

theorem BootRow.noReturns (k : BootRow) : k.row.returns = [] := by cases k <;> rfl

theorem BootRow.congr (k : BootRow) {L : Ledger} {v1 v2 : X86.Syntax.Reg → BitVec 64}
    (agree : ∀ reg ∈ k.row.regs, v1 reg = v2 reg) (c : k.claim L v2) : k.claim L v1 := by
  cases k <;> simp only [BootRow.claim] at c ⊢ <;>
    first
    | exact c
    | (rw [agree _ (List.mem_singleton_self _)]; exact c)

/-! ## The induction -/

/-- The facts at every live position, for histories of length at most `n`. -/
def BootIH (n : Nat) : Prop :=
  ∀ {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    ∀ (k : BootRow) ctx, Here s ctx → (∃ p ∈ k.row.live, onSpan h ctx p) →
      k.claim (pid1FdLedger h) ctx.get

/-- The anchor steps of a row establish its fact, given the facts at shorter or equal
histories. -/
def AnchorAt (k : BootRow) : Prop :=
  ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i : StepInputs},
    BootIH h0.length → Invariant installed h0 e0.before w0 → SourceFacts h0 e0.before →
    Control.selected e0.before → Engine.step P e0.before (.run i) = .next e0.after e0.events →
    (∃ p ∈ k.row.anchors, onSpan h0 (ThreadContext.capture e0.before) p) →
    (Control.selected e0.after → ReleasePC.reached e0.after.RIP.toNat = true →
      ∃ g, ∃ p ∈ k.row.live ++ k.row.anchors, onSpan g (ThreadContext.capture e0.after) p) →
    k.claim (pid1FdLedger h0) e0.after.regValue

/-- The edge after an anchor edge starts where it ended (`Sub.Kept.after_edge`, kept here below
`Machine/Invariant.lean`). -/
theorem anchor_edge {h0 rest : List Edge} {e0 : Edge} {s : KernelState}
    (reach : Reached installed (h0 ++ e0 :: rest) s) :
    Engine.step P e0.before e0.decision = .next e0.after e0.events ∧
    ((rest = [] ∧ s = e0.after) ∨ ∃ x post, rest = x :: post ∧ x.before = e0.after) := by
  obtain ⟨st, path⟩ := last_segment reach
  refine ⟨st, ?_⟩
  cases rest with
  | nil => cases path; exact .inl ⟨rfl, rfl⟩
  | cons x post => cases path; exact .inr ⟨_, _, rfl, rfl⟩

/-- Right after an anchor edge whose target is selected and measured, PID 1 is on the row
(`Sub.Kept.after_anchor_on`). -/
theorem anchor_after {r : Row} {h : List Edge} {s : KernelState} {w : Cursor}
    {ctx : ThreadContext} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) {h0 rest : List Edge} {e0 : Edge}
    (hEq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (selU : Control.selected e0.after) (reachedU : ReleasePC.reached e0.after.RIP.toNat = true) :
    ∃ g, ∃ p ∈ r.live ++ r.anchors, onSpan g (ThreadContext.capture e0.after) p := by
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  rcases (anchor_edge reach).2 with ⟨rfl, rfl⟩ | ⟨x, post, rfl, xb⟩
  · obtain ⟨p, mem, onp⟩ := on
    rw [here_selected selU here] at onp
    exact ⟨h, p, List.mem_append_left _ mem, onp⟩
  · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selU)
    obtain ⟨p, mem, onp⟩ := stay [] x post rfl _ hx (by rw [xb]; exact reachedU)
    rw [xb] at onp
    exact ⟨_, p, mem, onp⟩

theorem boot_claims_of_anchors (anchors : ∀ k, AnchorAt k) :
    ∀ n, BootIH n := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv src k ctx here on
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      Row.holds_of_regs k.row (BootRow.closed k) (fun pc mem => by rw [k.noHand] at mem; cases mem)
        k.noBytes (fun p mem => by rw [k.noDead] at mem; cases mem) inv (parts_of_src src)
        (fun split => parts_of_src (src_at src split)) ctx here on
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv src k ctx here on
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      Row.holds_of_regs k.row (BootRow.closed k) (fun pc mem => by rw [k.noHand] at mem; cases mem)
        k.noBytes (fun p mem => by rw [k.noDead] at mem; cases mem) inv (parts_of_src src)
        (fun split => parts_of_src (src_at src split)) ctx here on
    have len0 : h0.length ≤ n := by rw [hEq] at len; simp at len; omega
    have src0 := src_at src hEq
    have st := (anchor_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have ledger1 : pid1FdLedger h = pid1FdLedger (h0 ++ [e0]) :=
      ledger_stays (BootRow.safe k) (h0 ++ [e0]) h.length (Nat.le_refl _) inv
        (fun sp => (src.past sp).1.1) rest (by rw [hEq]; simp)
        (fun pre x post sp ctx' here' r' => by
          have one := stay pre x post sp ctx' here' r'
          simpa using one)
        (fun ctx' here' _ => by
          rw [Here.unique here' here]
          obtain ⟨p, pm, pon⟩ := on
          exact ⟨p, List.mem_append_left _ pm, pon⟩)
        ⟨ctx, here⟩
    have ledger2 : pid1FdLedger (h0 ++ [e0]) = pid1FdLedger h0 :=
      pid1FdLedger_snoc_other (by simp [fdReply, dec])
    have anch' : ∃ p ∈ k.row.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
      rcases anch with ⟨_, p⟩ | ⟨p, pm, _⟩
      · exact p
      · rw [k.noReturns] at pm
        cases pm
    have c0 := anchors k (fun l inv' src' k' ctx' here' on' => ih (Nat.le_trans l len0) inv' src' k'
      ctx' here' on') inv0 src0 sel0 st anch'
      (fun selU reachedU => anchor_after inv here on hEq stay selU reachedU)
    rw [ledger1, ledger2]
    exact k.congr regs c0

/-! ## Reading the facts -/

theorem ih_at {n : Nat} (ih : BootIH n) {h s w} (len : h.length ≤ n)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (k : BootRow) {lo hi : Nat} (mem : (⟨lo, hi, []⟩ : Span) ∈ k.row.live)
    (ge : lo ≤ s.RIP.toNat) (le : s.RIP.toNat ≤ hi) : k.claim (pid1FdLedger h) s.regValue :=
  ih len inv src k _ (here_capture sel) ⟨_, mem, ge, le, List.nil_prefix⟩

theorem ih_issue {n : Nat} (ih : BootIH n) {h s w} (len : h.length ≤ n)
    (inv : Invariant installed h s w) (src : SourceFacts h s) {t : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some t) (ph : t.phase = .syscall entry) (k : BootRow)
    {lo hi : Nat} {chain : List Nat} (mem : (⟨lo, hi, chain⟩ : Span) ∈ k.row.live)
    (ge : lo ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat)
    (le : (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ hi) (ch : chain <+: callSites h) :
    k.claim (pid1FdLedger h) (Pid1Prov.savedIssueContext entry).get :=
  ih len inv src k _ (.inr ⟨t, entry, found, .inl ph, rfl⟩) ⟨_, mem, ge, le, ch⟩

theorem anchor_at {h0 : List Edge} {s : KernelState} {L : List Span}
    (anch : ∃ p ∈ L, onSpan h0 (ThreadContext.capture s) p) :
    ∃ p ∈ L, p.lo ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ p.hi ∧ p.chain <+: callSites h0 := anch

/-- A conditional jump whose other exit is off the row went the way the row needs. -/
theorem branch_on {u : KernelState} {b : Bool} {t n : BitVec 64} {L : List Span}
    (next : u.RIP = if b = true then t else n) (selU : Control.selected u)
    (after : Control.selected u → ReleasePC.reached u.RIP.toNat = true →
      ∃ g, ∃ p ∈ L, onSpan g (ThreadContext.capture u) p) :
    (ReleasePC.reached n.toNat = true →
      L.all (fun p => !(decide (p.lo ≤ n.toNat) && decide (n.toNat ≤ p.hi))) = true → b = true) ∧
    (ReleasePC.reached t.toNat = true →
      L.all (fun p => !(decide (p.lo ≤ t.toNat) && decide (t.toNat ≤ p.hi))) = true → b = false) := by
  constructor
  · intro rn off
    cases hb : b
    · exfalso
      rw [hb] at next
      simp only [Bool.false_eq_true, ite_false] at next
      obtain ⟨g, p, pm, lo, hi, _⟩ := after selU (by rw [next]; exact rn)
      have one := List.all_eq_true.mp off p pm
      change p.lo ≤ u.RIP.toNat at lo
      change u.RIP.toNat ≤ p.hi at hi
      rw [next] at lo hi
      simp [lo, hi] at one
    · rfl
  · intro rt off
    cases hb : b
    · rfl
    · exfalso
      rw [hb] at next
      simp only [ite_true] at next
      obtain ⟨g, p, pm, lo, hi, _⟩ := after selU (by rw [next]; exact rt)
      have one := List.all_eq_true.mp off p pm
      change p.lo ≤ u.RIP.toNat at lo
      change u.RIP.toNat ≤ p.hi at hi
      rw [next] at lo hi
      simp [lo, hi] at one

/-- Copy of `Receive.cmpSpec_zf` (`LoadSym`). -/
theorem cmpSpec_zf' {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := by
  unfold cmpSpec subSpec
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : a - b ≠ 0#n := fun hz => by
      have h1 : a - b + b = 0#n + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp [hne]
  · simp only [beq_iff_eq] at h
    subst h
    simp [BitVec.sub_self]

theorem cmp_zf {x c : BitVec 64} (z : (cmpSpec x c).ZF = true) : x = c := by
  rw [cmpSpec_zf'] at z
  simpa using z

theorem cmp_le {x c : BitVec 64} (z : (cmpSpec x c).CF = true ∨ (cmpSpec x c).ZF = true) :
    x.toNat ≤ c.toNat := by
  rcases z with cf | zf
  · unfold cmpSpec subSpec at cf
    simp at cf
    omega
  · rw [cmp_zf zf]
    exact Nat.le_refl _

theorem test_zf {x : BitVec 64} (z : ((x.setWidth 8 &&& x.setWidth 8) == 0) = true) :
    x.setWidth 8 = 0 := by
  simpa using z

/-- The value a RET right after a SYSCALL leaves in `rax`. -/
theorem ret_rax {pc : Nat} (chk : (regsAt pc).any (fun l => decide (X86.Syntax.Reg.rax ∉ l)) = true)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) {entry : SyscallEntry}
    {v : BitVec 64} (cap : ThreadContext.capture s = entry.complete v) : u.regValue .rax = v := by
  rw [reg_kept chk inv sel ip step]
  exact (congrArg (fun c : ThreadContext => c.get .rax) cap).trans (complete_rax _ _)

/-! ## The anchors -/

private theorem anchor_a_at : AnchorAt .a := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Empty (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootA, List.mem_cons, List.mem_nil_iff, or_false] at pm
  rcases pm with rfl | rfl
  · -- the entry
    have at0 : e0.before.RIP.toNat = 0x400000 := by dsimp only at lo hi; omega
    rw [ledger_entry inv0 src0 sel0 at0]
    exact fun _ => rfl
  · -- `je 0x400990` at `0x400999`, taken
    have ipN : e0.before.RIP.toNat = 0x400999 := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x400999 := BitVec.eq_of_toNat_eq ipN
    have m0 := inv0.endpoint.refined.machine
    obtain ⟨_, ext, _, next⟩ := Receive.jumpForm_step_exact (.jcc8 4 0xf5) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) st
    change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
      then (JumpForm.jcc8 4 0xf5).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 (JumpForm.jcc8 4 0xf5).length)) at next
    rw [ip0] at next
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold CryptoBridge.KernelTables; rw [ext])
    have taken := (branch_on next selU after).1 (by decide +kernel) (by decide +kernel)
    obtain ⟨pre, x, post, j, c, split, invX, srcX, _, selX, inQ, stepX, set, ledgerEq⟩ :=
      own_back inv0 src0 sel0 (Q := [0x400995]) (by rw [ipN]; decide +kernel)
        (by rw [ipN]; decide +kernel)
    have ipX : x.before.RIP = 0x400995 := BitVec.eq_of_toNat_eq (by simpa using inQ)
    have eff := (F400980P0.row400995.step invX.endpoint.refined.machine selX ipX stepX).1
    have selXU : Control.selected x.after :=
      Receive.selected_of_tables selX (CryptoBridge.kernelTables_of_effect eff)
    have capEq : ThreadContext.capture x.after = ThreadContext.capture e0.before :=
      Option.some.inj ((Control.activeContext selXU.1 selXU.2).symm.trans set)
    have z : (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF =
        (cmpSpec (x.before.regValue .rax) 0xfffffffffffffffc).ZF := eff.flags.2.2.2.1
    have flagsEq : e0.before.RFLAGS = x.after.RFLAGS :=
      (congrArg ThreadContext.RFLAGS capEq).symm
    rw [condHolds_4, flagsEq, z] at taken
    have raxV := cmp_zf taken
    have lenX : pre.length ≤ h0.length := by rw [split]; simp
    have prev := ih_at ih lenX invX srcX selX .r1 (lo := 0x400995) (hi := 0x40099b)
      (by simp [BootRow.row, bootR1]) (by rw [ipX]; decide) (by rw [ipX]; decide)
    rw [ledgerEq]
    rcases prev with ⟨_, e⟩ | ⟨z0, _⟩
    · exact e
    · rw [raxV] at z0
      exact absurd z0 (by decide)

private theorem anchor_r1_at (agree : SourceAgreement) : AnchorAt .r1 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Opened OneAt0 (e0.after.regValue .rax) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootR1, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400388 := by dsimp only at lo hi; omega
  obtain ⟨pre, x, post, entry, v, c, split, invX, srcX, _, ⟨t, found, ph⟩, cap, row, at2, _,
    answers, r, _, _, _, eff⟩ :=
    return_effect_of_agreement agree inv0 src0 sel0 (by rw [ipN]; decide +kernel) (by rw [ipN]; decide +kernel)
  have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400386 := by omega
  rw [issue] at row
  have nr := row_number row (m := 2) (by decide +kernel)
  have lenX : pre.length ≤ h0.length := by rw [split]; simp
  have prev : Empty (pid1FdLedger pre) := ih_issue ih lenX invX srcX found ph .a
    (lo := 0x400370) (hi := 0x400386) (chain := []) (by simp [BootRow.row, bootA])
    (by rw [issue]; decide) (by rw [issue]; decide) List.nil_prefix
  rw [ret_rax (pc := 0x400388) (by decide +kernel) inv0 sel0 ipN st cap]
  exact opened_one prev (eff.opened nr)

private theorem anchor_b_at : AnchorAt .b := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Opened OneAt0 (e0.after.regValue .r14) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootB, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x40099b := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x40099b := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .r14 = e0.before.regValue .rax :=
    (F400980P0.row40099b.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .r1 (lo := 0x400995) (hi := 0x40099b)
    (by simp [BootRow.row, bootR1]) (by omega) (by omega)

private theorem anchor_b2_at : AnchorAt .b2 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Opened OneAt0 (e0.after.regValue .rdi) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootB2, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400a69 := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x400a69 := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rdi = e0.before.regValue .r14 :=
    (F400980P0.row400a69.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .b (lo := 0x4009b5) (hi := 0x400a69)
    (by simp [BootRow.row, bootB]) (by omega) (by omega)

private theorem anchor_c_at (agree : SourceAgreement) : AnchorAt .c := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Empty (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, chain⟩ := anchor_at anch
  simp only [BootRow.row, bootC, List.mem_cons, List.mem_nil_iff, or_false] at pm
  rcases pm with rfl | rfl
  · -- the RET of the marker's `close`
    have ipN : e0.before.RIP.toNat = 0x400234 := by dsimp only at lo hi; omega
    obtain ⟨pre, x, post, entry, v, c, split, invX, srcX, _, ⟨t, found, ph⟩, cap, row, at2, sites,
      answers, r, _, _, _, eff⟩ :=
      return_effect_of_agreement agree inv0 src0 sel0 (by rw [ipN]; decide +kernel)
        (by rw [ipN]; decide +kernel)
    have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 := by omega
    rw [issue] at row
    have nr := row_number row (m := 3) (by decide +kernel)
    have lenX : pre.length ≤ h0.length := by rw [split]; simp
    have prev := ih_issue ih lenX invX srcX found ph .b2 (lo := 0x400220) (hi := 0x400232)
      (chain := [0x400a6c]) (by simp [BootRow.row, bootB2]) (by rw [issue]; decide)
      (by rw [issue]; decide) (by rw [← sites]; exact chain)
    exact closed_one prev (eff.closed nr)
  · -- `je 0x400a88` at `0x400a91`, taken
    have ipN : e0.before.RIP.toNat = 0x400a91 := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x400a91 := BitVec.eq_of_toNat_eq ipN
    have m0 := inv0.endpoint.refined.machine
    obtain ⟨_, ext, _, next⟩ := Receive.jumpForm_step_exact (.jcc8 4 0xf5) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) st
    change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
      then (JumpForm.jcc8 4 0xf5).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 (JumpForm.jcc8 4 0xf5).length)) at next
    rw [ip0] at next
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold CryptoBridge.KernelTables; rw [ext])
    have taken := (branch_on next selU after).1 (by decide +kernel) (by decide +kernel)
    obtain ⟨pre, x, post, j, c, split, invX, srcX, _, selX, inQ, stepX, set, ledgerEq⟩ :=
      own_back inv0 src0 sel0 (Q := [0x400a8d]) (by rw [ipN]; decide +kernel)
        (by rw [ipN]; decide +kernel)
    have ipX : x.before.RIP = 0x400a8d := BitVec.eq_of_toNat_eq (by simpa using inQ)
    have eff := (F400980P0.row400a8d.step invX.endpoint.refined.machine selX ipX stepX).1
    have selXU : Control.selected x.after :=
      Receive.selected_of_tables selX (CryptoBridge.kernelTables_of_effect eff)
    have capEq : ThreadContext.capture x.after = ThreadContext.capture e0.before :=
      Option.some.inj ((Control.activeContext selXU.1 selXU.2).symm.trans set)
    have z : (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF =
        (cmpSpec (x.before.regValue .rax) 0xfffffffffffffffc).ZF := eff.flags.2.2.2.1
    have flagsEq : e0.before.RFLAGS = x.after.RFLAGS :=
      (congrArg ThreadContext.RFLAGS capEq).symm
    rw [condHolds_4, flagsEq, z] at taken
    have raxV := cmp_zf taken
    have lenX : pre.length ≤ h0.length := by rw [split]; simp
    have prev := ih_at ih lenX invX srcX selX .r3 (lo := 0x400a8d) (hi := 0x400a99)
      (by simp [BootRow.row, bootR3]) (by rw [ipX]; decide) (by rw [ipX]; decide)
    rw [ledgerEq]
    rcases prev with ⟨_, e⟩ | ⟨z0, _⟩
    · exact e
    · rw [raxV] at z0
      exact absurd z0 (by decide)

/-- The literal path pointer and flags the wrapper issuing at `pc` loads, if both are literals
(the per-site form of `Sub.Pid1OpenSites.openArguments_of_table`'s check). -/
def litPair (pc : Nat) : Option (Nat × Nat) :=
  match wrapperState pc with
  | none => none
  | some w =>
    if decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) then
      match w.registers .rdi, w.registers .rsi with
      | .literal p, .literal f => some (p, f)
      | _, _ => none
    else none

/-- The saved path pointer and flags of a PID-1 call issued at `pc`, from the PID-1 table (the
per-site form of `Sub.Pid1OpenSites.openArguments_of_table`). -/
theorem openArgs_at {h s} {entry : SyscallEntry}
    (facts : HoldsAt gateTable h s (Pid1Prov.savedIssueContext entry)) {pc p f : Nat}
    (ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = pc) (chk : litPair pc = some (p, f)) :
    (Engine.syscallArguments entry.context).arg1.toNat = p ∧
      (Engine.syscallArguments entry.context).arg2.toNat = f := by
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt (Pid1Prov.savedIssueContext entry).RIP.toNat at mem
  rw [ip] at mem
  cases where_ : wrapperState pc with
  | none => simp [litPair, where_] at chk
  | some w =>
    simp only [litPair, where_] at chk
    split at chk
    next good =>
      simp only [decide_eq_true_eq] at good
      obtain ⟨first, last, parent⟩ := good
      simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
        List.mem_singleton] at mem
      subst c
      cases path : w.registers .rdi <;> cases flags : w.registers .rsi <;>
        simp only [path, flags, reduceCtorEq] at chk
      next literal.literal p' f' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at chk
        obtain ⟨rfl, rfl⟩ := chk
        exact ⟨literal_of_facts vals path, literal_of_facts vals flags⟩
    next => cases chk

/-- A free slot and the NSM path at PID 1's pending `open` of `/dev/nsm` (`0x4003a6`). -/
theorem nsm_open_installs {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cur : s.external.current = some pid1) {t : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some t) (ph : t.phase = .syscall entry)
    (issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003a6)
    (nr : (Engine.syscallNumber entry.context).toNat = 2) {answers r}
    (ran : Syscalls.execute s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) = .ok r)
    {fd : Nat} {f : OpenFile} (free : Pid1SlotFree s fd)
    (held : descriptorFile? {s with external := r.kernel} pid1 fd = some f) :
    f.target = .driver (.nsm 2) := by
  obtain ⟨call, _, _, entryEq⟩ := pendingSyscall?_of cur found ph
  subst entryEq
  have number : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
  have facts := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨t, found, .inl ph⟩ (by rw [issue]; decide +kernel)
  have args := openArgs_at (p := 0x4070fc) (f := 0x80002) facts issue (by decide +kernel)
  have layout := inv.endpoint.refined.machine.images
  have stored : memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
      some ("/dev/nsm".toUTF8.push 0) := args.1 ▸ Boot.literal_at layout found .nsmPath
  obtain ⟨within, ordinary⟩ := Pid1Prov.pendingOpenFlagsAndPage_of_table inv src.machine
    src.extra.transfers src.prefixMachine call number
  rw [number] at ran
  exact pid1_open_nsm_target inv cur stored within ordinary ran free held

private theorem anchor_r3_at (agree : SourceAgreement) : AnchorAt .r3 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Opened NsmOnly (e0.after.regValue .rax) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootR3, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x4003a8 := by dsimp only at lo hi; omega
  obtain ⟨pre, x, post, entry, v, c, split, invX, srcX, cur, ⟨t, found, ph⟩, cap, row, at2, _,
    answers, r, ran, out, back, eff⟩ :=
    return_effect_of_agreement agree inv0 src0 sel0 (by rw [ipN]; decide +kernel) (by rw [ipN]; decide +kernel)
  have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003a6 := by omega
  have row' := row
  rw [issue] at row'
  have nr := row_number row' (m := 2) (by decide +kernel)
  have lenX : pre.length ≤ h0.length := by rw [split]; simp
  have prev : Empty (pid1FdLedger pre) := ih_issue ih lenX invX srcX found ph .c
    (lo := 0x400390) (hi := 0x4003a6) (chain := []) (by simp [BootRow.row, bootC])
    (by rw [issue]; decide) (by rw [issue]; decide) List.nil_prefix
  rw [ret_rax (pc := 0x4003a8) (by decide +kernel) inv0 sel0 ipN st cap]
  rcases opened_empty prev (eff.opened nr) with ⟨msb, e1⟩ | ⟨rfl, g, slot, _, rest⟩
  · exact .inl ⟨msb, e1⟩
  · refine .inr ⟨rfl, ⟨g, slot, ?_⟩, rest⟩
    -- the file in slot 0 is the one the call installed, which is the NSM device
    have number : Engine.syscallNumber entry.context = 2 := BitVec.eq_of_toNat_eq nr
    have ran' := ran
    rw [number] at ran'
    obtain ⟨v', out', _, failed | ⟨fd, f, veq, low, installed, _⟩⟩ :=
      pid1_open_execute cur invX.endpoint.noKvm (agree invX srcX).noReserved ran'
    · rw [out] at out'
      cases out'
      exact absurd failed.1 (by decide)
    · obtain ⟨g', slot', _, kept⟩ := back fd f installed
      have fd0 : fd = 0 := by
        rcases Nat.eq_zero_or_pos fd with z | pos
        · exact z
        · rw [rest fd (Nat.pos_iff_ne_zero.mp pos)] at slot'
          cases slot'
      subst fd0
      rw [slot] at slot'
      cases slot'
      have free : Pid1SlotFree x.before 0 := fun task tbl a b => (low task tbl a b).1
      exact nsm_kept kept (nsm_open_installs invX srcX cur found ph issue nr ran free installed)

private theorem anchor_df_at : AnchorAt .df := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show NsmOnly (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootDF, List.mem_cons, List.mem_nil_iff, or_false] at pm
  have m0 := inv0.endpoint.refined.machine
  rcases pm with rfl | rfl
  · -- `ja 0x4009a6` at `0x400a99`, not taken
    have ipN : e0.before.RIP.toNat = 0x400a99 := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x400a99 := BitVec.eq_of_toNat_eq ipN
    obtain ⟨_, ext, _, next⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xffffff07) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) st
    change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
      then (JumpForm.jcc32 7 0xffffff07).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 7 0xffffff07).length)) at next
    rw [ip0] at next
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold CryptoBridge.KernelTables; rw [ext])
    have stays := (branch_on next selU after).2 (by decide +kernel) (by decide +kernel)
    obtain ⟨pre, x, post, j, c, split, invX, srcX, _, selX, inQ, stepX, set, ledgerEq⟩ :=
      own_back inv0 src0 sel0 (Q := [0x400a93]) (by rw [ipN]; decide +kernel)
        (by rw [ipN]; decide +kernel)
    have ipX : x.before.RIP = 0x400a93 := BitVec.eq_of_toNat_eq (by simpa using inQ)
    have eff := (F400980P0.row400a93.step invX.endpoint.refined.machine selX ipX stepX).1
    have selXU : Control.selected x.after :=
      Receive.selected_of_tables selX (CryptoBridge.kernelTables_of_effect eff)
    have capEq : ThreadContext.capture x.after = ThreadContext.capture e0.before :=
      Option.some.inj ((Control.activeContext selXU.1 selXU.2).symm.trans set)
    have z : (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF =
        (cmpSpec (x.before.regValue .rax) 0x7fffffff).ZF := eff.flags.2.2.2.1
    have cf : (StatusFlags.ofRFLAGS x.after.RFLAGS).CF =
        (cmpSpec (x.before.regValue .rax) 0x7fffffff).CF := eff.flags.1
    have flagsEq : e0.before.RFLAGS = x.after.RFLAGS :=
      (congrArg ThreadContext.RFLAGS capEq).symm
    rw [flagsEq] at stays
    have below : (x.before.regValue .rax).toNat ≤ 0x7fffffff := by
      apply cmp_le (c := 0x7fffffff)
      rw [← z, ← cf]
      revert stays
      generalize StatusFlags.ofRFLAGS x.after.RFLAGS = fl
      cases hc : fl.CF <;> cases hz : fl.ZF <;> simp [condHolds, hc, hz]
    have lenX : pre.length ≤ h0.length := by rw [split]; simp
    have prev := ih_at ih lenX invX srcX selX .r3 (lo := 0x400a8d) (hi := 0x400a99)
      (by simp [BootRow.row, bootR3]) (by rw [ipX]; decide) (by rw [ipX]; decide)
    rw [ledgerEq]
    rcases prev with ⟨msb, _⟩ | ⟨_, only⟩
    · rw [BitVec.msb_eq_decide] at msb
      simp only [decide_eq_true_eq] at msb
      omega
    · exact only
  · -- `jne 0x4009a6` at `0x400abe`, not taken
    have ipN : e0.before.RIP.toNat = 0x400abe := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x400abe := BitVec.eq_of_toNat_eq ipN
    obtain ⟨_, ext, _, next⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffffee2) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) st
    change e0.after.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
      then (JumpForm.jcc32 5 0xfffffee2).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 5 0xfffffee2).length)) at next
    rw [ip0] at next
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold CryptoBridge.KernelTables; rw [ext])
    have stays := (branch_on next selU after).2 (by decide +kernel) (by decide +kernel)
    obtain ⟨pre, x, post, j, c, split, invX, srcX, _, selX, inQ, stepX, set, ledgerEq⟩ :=
      own_back inv0 src0 sel0 (Q := [0x400abc]) (by rw [ipN]; decide +kernel)
        (by rw [ipN]; decide +kernel)
    have ipX : x.before.RIP = 0x400abc := BitVec.eq_of_toNat_eq (by simpa using inQ)
    have eff := (F400980P0.row400abc.step invX.endpoint.refined.machine selX ipX stepX).1
    have selXU : Control.selected x.after :=
      Receive.selected_of_tables selX (CryptoBridge.kernelTables_of_effect eff)
    have capEq : ThreadContext.capture x.after = ThreadContext.capture e0.before :=
      Option.some.inj ((Control.activeContext selXU.1 selXU.2).symm.trans set)
    have z : (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF =
        ((x.before.regValue .rax).setWidth 8 &&& (x.before.regValue .rax).setWidth 8 == 0) :=
      eff.flags.2.2.2.1
    have flagsEq : e0.before.RFLAGS = x.after.RFLAGS :=
      (congrArg ThreadContext.RFLAGS capEq).symm
    rw [flagsEq] at stays
    have zf : (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF = true := by
      revert stays
      generalize StatusFlags.ofRFLAGS x.after.RFLAGS = fl
      cases hz : fl.ZF <;> simp [condHolds, hz]
    rw [z] at zf
    have al0 := test_zf zf
    have lenX : pre.length ≤ h0.length := by rw [split]; simp
    have prev := ih_at ih lenX invX srcX selX .hb (lo := 0x400abc) (hi := 0x400abe)
      (by simp [BootRow.row, bootHB]) (by rw [ipX]; decide) (by rw [ipX]; decide)
    rw [ledgerEq]
    rcases prev with only | ne
    · exact only
    · exact absurd al0 ne

private theorem anchor_r4_at (agree : SourceAgreement) : AnchorAt .r4 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rax) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootR4, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x4001dc := by dsimp only at lo hi; omega
  obtain ⟨pre, x, post, entry, v, c, split, invX, srcX, _, ⟨t, found, ph⟩, cap, row, at2, _,
    answers, r, _, _, _, eff⟩ :=
    return_effect_of_agreement agree inv0 src0 sel0 (by rw [ipN]; decide +kernel) (by rw [ipN]; decide +kernel)
  have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4001da := by omega
  rw [issue] at row
  have nr := row_number row (m := 41) (by decide +kernel)
  have lenX : pre.length ≤ h0.length := by rw [split]; simp
  have prev : NsmOnly (pid1FdLedger pre) := ih_issue ih lenX invX srcX found ph .df
    (lo := 0x4001c0) (hi := 0x4001da) (chain := []) (by simp [BootRow.row, bootDF])
    (by rw [issue]; decide) (by rw [issue]; decide) List.nil_prefix
  rw [ret_rax (pc := 0x4001dc) (by decide +kernel) inv0 sel0 ipN st cap]
  exact sock_alloc prev (eff.socketed nr)

private theorem anchor_e1_at : AnchorAt .e1 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rbx) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootE1, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x40051d := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x40051d := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rbx = e0.before.regValue .rax :=
    (F400510.row40051d.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .r4 (lo := 0x40051d) (hi := 0x40051d)
    (by simp [BootRow.row, bootR4]) (by omega) (by omega)

private theorem anchor_e2_at : AnchorAt .e2 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rdx) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootE2, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400552 := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x400552 := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rdx = e0.before.regValue .rbx :=
    (F400510.row400552.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .e1 (lo := 0x400520) (hi := 0x400552)
    (by simp [BootRow.row, bootE1]) (by omega) (by omega)

private theorem anchor_e3_at : AnchorAt .e3 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rdi) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootE3, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400ab4 := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x400ab4 := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rdi = e0.before.regValue .rdx :=
    (F400980P0.row400ab4.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .e2 (lo := 0x400aac) (hi := 0x400ab4)
    (by simp [BootRow.row, bootE2]) (by omega) (by omega)

private theorem anchor_e4_at : AnchorAt .e4 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rbx) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootE4, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400564 := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x400564 := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rbx = e0.before.regValue .rdi :=
    (F400560.row400564.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .e3 (lo := 0x400560) (hi := 0x400564)
    (by simp [BootRow.row, bootE3]) (by omega) (by omega)

private theorem anchor_e5_at : AnchorAt .e5 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show Sock (e0.after.regValue .rdi) (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootE5, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x4005c8 := by dsimp only at lo hi; omega
  have ip0 : e0.before.RIP = 0x4005c8 := BitVec.eq_of_toNat_eq ipN
  have w : e0.after.regValue .rdi = e0.before.regValue .rbx :=
    (F400560.row4005c8.step inv0.endpoint.refined.machine sel0 ip0 st).1.writes
  rw [w]
  exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .e4 (lo := 0x400567) (hi := 0x4005c8)
    (by simp [BootRow.row, bootE4]) (by omega) (by omega)

private theorem anchor_r5_at (agree : SourceAgreement) : AnchorAt .r5 := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show NsmOnly (pid1FdLedger h0)
  obtain ⟨p, pm, lo, hi, chain⟩ := anchor_at anch
  simp only [BootRow.row, bootR5, List.mem_cons, List.mem_nil_iff, or_false] at pm
  subst pm
  have ipN : e0.before.RIP.toNat = 0x400234 := by dsimp only at lo hi; omega
  obtain ⟨pre, x, post, entry, v, c, split, invX, srcX, _, ⟨t, found, ph⟩, cap, row, at2, sites,
    answers, r, _, _, _, eff⟩ :=
    return_effect_of_agreement agree inv0 src0 sel0 (by rw [ipN]; decide +kernel) (by rw [ipN]; decide +kernel)
  have issue : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 := by omega
  rw [issue] at row
  have nr := row_number row (m := 3) (by decide +kernel)
  have lenX : pre.length ≤ h0.length := by rw [split]; simp
  have prev := ih_issue ih lenX invX srcX found ph .e5 (lo := 0x400220) (hi := 0x400232)
    (chain := [0x4005cb]) (by simp [BootRow.row, bootE5]) (by rw [issue]; decide)
    (by rw [issue]; decide) (by rw [← sites]; exact chain)
  exact closed_sock prev (eff.closed nr)

private theorem anchor_hb_at : AnchorAt .hb := by
  intro h0 e0 w0 i ih inv0 src0 sel0 st anch after
  show NsmOnly (pid1FdLedger h0) ∨ (e0.after.regValue .rax).setWidth 8 ≠ 0
  obtain ⟨p, pm, lo, hi, _⟩ := anchor_at anch
  simp only [BootRow.row, bootHB, List.mem_cons, List.mem_nil_iff, or_false] at pm
  have m0 := inv0.endpoint.refined.machine
  rcases pm with rfl | rfl | rfl
  · -- `mov al, 1` at `0x4005b9`
    have ipN : e0.before.RIP.toNat = 0x4005b9 := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x4005b9 := BitVec.eq_of_toNat_eq ipN
    have w : e0.after.regValue .rax = mergeGPR 8 1 (e0.before.regValue .rax) :=
      (F400560.row4005b9.step m0 sel0 ip0 st).1.writes
    right
    rw [w, setWidth_mergeGPR8]
    decide
  · -- `shr rax, 63` at `0x4005d0`, after the heartbeat's `close`
    have ipN : e0.before.RIP.toNat = 0x4005d0 := by dsimp only at lo hi; omega
    left
    exact ih_at ih (Nat.le_refl _) inv0 src0 sel0 .r5 (lo := 0x4005d0) (hi := 0x4005d0)
      (by simp [BootRow.row, bootR5]) (by omega) (by omega)
  · -- `mov al, 1` at `0x4005dc`
    have ipN : e0.before.RIP.toNat = 0x4005dc := by dsimp only at lo hi; omega
    have ip0 : e0.before.RIP = 0x4005dc := BitVec.eq_of_toNat_eq ipN
    have w : e0.after.regValue .rax = mergeGPR 8 1 (e0.before.regValue .rax) :=
      (F400560.row4005dc.step m0 sel0 ip0 st).1.writes
    right
    rw [w, setWidth_mergeGPR8]
    decide

theorem anchors_of_agreement (agree : SourceAgreement) : ∀ k, AnchorAt k
  | .a => anchor_a_at | .r1 => anchor_r1_at agree | .b => anchor_b_at
  | .b2 => anchor_b2_at | .c => anchor_c_at agree | .r3 => anchor_r3_at agree
  | .df => anchor_df_at | .r4 => anchor_r4_at agree | .e1 => anchor_e1_at
  | .e2 => anchor_e2_at | .e3 => anchor_e3_at | .e4 => anchor_e4_at
  | .e5 => anchor_e5_at | .r5 => anchor_r5_at agree | .hb => anchor_hb_at

/-- The boot rows' facts at every live position of PID 1. -/
theorem boot_claim_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (k : BootRow) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ k.row.live, onSpan h ctx p) : k.claim (pid1FdLedger h) ctx.get :=
  boot_claims_of_anchors (anchors_of_agreement agree) h.length (Nat.le_refl _) inv src k ctx here on

theorem boot_claim (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (k : BootRow) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ k.row.live, onSpan h ctx p) : k.claim (pid1FdLedger h) ctx.get :=
  boot_claim_of_agreement (agreesAt frame) inv src k here on

/-! ## The two boot leaves -/

theorem here_pending {s : KernelState} (call : KernelData.PendingSyscall s.external pid1) :
    Here s (Pid1Prov.savedIssueContext call.entry) :=
  .inr ⟨call.task, call.entry, Option.get_mem call.present, .inl (Cleanup.phase_of_pending call),
    rfl⟩

/-- `Pid1Cases.socketWrapperOnlyNsm`: the socket wrapper's SYSCALL is issued with the NSM device
alone. -/
theorem socketWrapperOnlyNsm_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (ret : call.entry.returnPoint.rip = 0x4001dc) :
    ∃ fd, Pid1Descriptor s fd (.driver (.nsm 2)) ∧ ∀ n, n ≠ fd → Pid1SlotFree s n := by
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x4001da := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]
    rfl
  have only : NsmOnly (pid1FdLedger h) := boot_claim_of_agreement agree inv src .df (here_pending call)
    ⟨⟨0x4001c0, 0x4001da, []⟩, by simp [BootRow.row, bootDF], by rw [ip]; decide,
      by rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨⟨g, slot, tg⟩, rest⟩ := only
  exact socketWrapperOnlyNsm_of_ledger (agree inv src) slot tg rest

theorem open_pcs {pc : Nat} (mem : (pc, 2) ∈ Coverage.syscallRows) :
    pc ∈ [0x400386, 0x4003a6, 0x4003c6, 0x4003e6] := by
  have chk : ∀ r ∈ Coverage.syscallRows, r.2 = 2 →
      r.1 ∈ [0x400386, 0x4003a6, 0x4003c6, 0x4003e6] := by decide +kernel
  exact chk _ mem rfl

/-- The flags at an `open` issued where the wrapper loads the model file's flags. -/
theorem model_flags {h s} {entry : SyscallEntry}
    (facts : HoldsAt gateTable h s (Pid1Prov.savedIssueContext entry)) {pc : Nat}
    (ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = pc)
    (chk : (litPair pc).any (fun pf => decide (pf.2 ∈ [0x800c1, 0x80201])) = true) :
    (Engine.syscallArguments entry.context).arg2.toNat ∈ [0x800c1, 0x80201] := by
  cases lp : litPair pc with
  | none => rw [lp] at chk; cases chk
  | some pf =>
    rw [lp] at chk
    obtain ⟨p, f⟩ := pf
    rw [(openArgs_at facts ip lp).2]
    simpa using chk

/-- `Pid1Cases.pid1BootOpenSite`: an `open` of PID 1 with the marker's or the NSM device's flags
is issued with slot 0 free. -/
theorem pid1BootOpenSite_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (boot : (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201]) :
    Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0)) := by
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have ph := Cleanup.phase_of_pending call
  have mem := (complete_row src.machine found (.inl ph) 0).1
  rw [number] at mem
  have pcs := open_pcs mem
  have facts := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨call.task, found, .inl ph⟩ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
      rcases pcs with e | e | e | e <;> rw [e] <;> decide +kernel)
  have zero : pid1FdLedger h 0 = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with e | e | e | e
    · have empty : Empty (pid1FdLedger h) := boot_claim_of_agreement agree inv src .a (here_pending call)
        ⟨⟨0x400370, 0x400386, []⟩, by simp [BootRow.row, bootA], by rw [e]; decide,
          by rw [e]; decide, List.nil_prefix⟩
      exact empty 0
    · have empty : Empty (pid1FdLedger h) := boot_claim_of_agreement agree inv src .c (here_pending call)
        ⟨⟨0x400390, 0x4003a6, []⟩, by simp [BootRow.row, bootC], by rw [e]; decide,
          by rw [e]; decide, List.nil_prefix⟩
      exact empty 0
    · exact absurd (model_flags facts e (by decide +kernel)) boot
    · exact absurd (model_flags facts e (by decide +kernel)) boot
  exact pid1BootOpenSite_of_ledger inv src.machine call number boot facts
    (agree inv src) zero

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
