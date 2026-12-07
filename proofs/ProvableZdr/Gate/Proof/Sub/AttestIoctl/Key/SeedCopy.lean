import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedRecord
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P02

/-! # `SeedCopied`: the qword copy `0x401b9d .. 0x401bd5`

At the intoRecord CALL `0x401bed` the seed copy `[0x447bb0, 0x447bd0)` holds what the observed
seed `[0x447a50, 0x447a70)` holds. The copy is four load/store pairs (`rsp = 0x4479d0`):

| qword | load | store |
|---|---|---|
| 3 | `0x401b9d` `rax ← [0x447a68]` | `0x401ba5` `[0x447bc8] ← rax` |
| 2 | `0x401bad` `rax ← [0x447a60]` | `0x401bb5` `[0x447bc0] ← rax` |
| 0 | `0x401bbd` `rax ← [0x447a50]` | `0x401bd5` `[0x447bb0] ← rax` |
| 1 | `0x401bc5` `rcx ← [0x447a58]` | `0x401bcd` `[0x447bb8] ← rcx` |

Each pair takes two rows, joined by a fact about one state (no edge is shared):
* the load row (anchor: the load) gives, at the store's PC, `[A, A+8)` = the register's bytes;
* the store row (anchor: the store) keeps `[D, D+8)` and `[A, A+8)` from the store to `0x401bed`;
  at the store, `[D, D+8)` became the register and `[A, A+8)` stayed (the store writes `[D, D+8)`
  only). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus
open ProvableZdr.Gate.Contracts.Wire

/-! ### Generic tools -/

/-- A store of `width` bytes at `base` writes no address outside `[base, base + width)` (copy of
`Sub.SealSite.misses`, private). -/
theorem misses' {base : BitVec 64} {lo width a : Nat} (place : base.toNat = lo)
    (fits : lo + width ≤ 2^64) (apart : a < lo ∨ lo + width ≤ a) :
    ¬ ∃ n < width, a = (base + BitVec.ofNat 64 n).toNat := by
  rintro ⟨n, hn, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), place,
    Nat.mod_eq_of_lt (by omega)] at apart
  omega

/-- A qword load at a gate PC `L`: the register gets the qword at `a`, memory is kept. -/
def LoadStep (L : Nat) (reg : X86.Syntax.Reg) (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = BitVec.ofNat 64 L →
    Engine.step P s (.run i) = .next u es →
    u.regValue reg = memLoad s.external (BitVec.ofNat 64 a) 64 ∧
      ∀ b, Control.gateByte u b = Control.gateByte s b

/-- A qword store at a gate PC `S` of `reg` to `d`: `[d, d+8)` holds the register, PID 1 stays
selected, and `[a, a+8)` is kept. -/
def StoreStep (S : Nat) (reg : X86.Syntax.Reg) (d a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = BitVec.ofNat 64 S →
    Engine.step P s (.run i) = .next u es →
    memLoad u.external (BitVec.ofNat 64 d) 64 = s.regValue reg ∧ Control.selected u ∧
      ∀ k < 8, Control.gateByte u (a + k) = Control.gateByte s (a + k)

/-- At a live position of a load row, the bytes `[a, a+8)` are the register's bytes. -/
theorem load_at {r : Row} {L a : Nat} {reg : X86.Syntax.Reg}
    (anchors : r.anchors = [Span.at L]) (returns : r.returns = []) (regMem : reg ∈ r.regs)
    (srcQ : ∀ k < 8, r.Q (a + k))
    (holds : ∀ {h s w}, Invariant installed h s w → r.Holds h s)
    (ld : LoadStep L reg a) (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) (small : L < 2 ^ 64)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ctxOf s) p) :
    ∀ k < 8, Control.gateByte s (a + k) = some (storedByte (s.regValue reg) k) := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, bytes, _⟩ :=
    holds inv (ctxOf s) (here_of sel) on
  have ip := at_anchor anchors returns anch small
  obtain ⟨val, same⟩ := ld inv0 sel0 ip (anchor_step inv eq dec)
  have r := regs reg regMem
  change s.regValue reg = _ at r
  intro k hk
  rw [bytes _ (srcQ k hk), same, r, val]
  exact Receive.stored_word_bytes inv0.endpoint.refined.machine sel0 a _ rfl lo hi k hk

/-- At a live position of a store row, `[d, d+8)` holds what `[a, a+8)` holds, when at the
store's PC `[a, a+8)` is the stored register's bytes. -/
theorem store_at {r : Row} {S a d : Nat} {reg : X86.Syntax.Reg}
    (anchors : r.anchors = [Span.at S]) (returns : r.returns = [])
    (srcQ : ∀ k < 8, r.Q (a + k)) (dstQ : ∀ k < 8, r.Q (d + k))
    (holds : ∀ {h s w}, Invariant installed h s w → r.Holds h s)
    (before : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = BitVec.ofNat 64 S → ∀ k < 8, Control.gateByte s (a + k) = some (storedByte (s.regValue reg) k))
    (st : StoreStep S reg d a) (lo : 0x408000 ≤ d) (hi : d + 8 ≤ 0x554728) (small : S < 2 ^ 64)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ctxOf s) p) :
    ∀ k < 8, ∀ v, Control.gateByte s (a + k) = some v → Control.gateByte s (d + k) = some v := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, _⟩ :=
    holds inv (ctxOf s) (here_of sel) on
  have ip := at_anchor anchors returns anch small
  obtain ⟨val, selA, frame⟩ := st inv0 sel0 ip (anchor_step inv eq dec)
  obtain ⟨wA, invA⟩ := after_inv inv eq
  intro k hk v read
  rw [bytes _ (srcQ k hk), frame k hk, before inv0 sel0 ip k hk] at read
  rw [bytes _ (dstQ k hk),
    Receive.stored_word_bytes invA.endpoint.refined.machine selA d _ val lo hi k hk]
  exact read

/-! ### The steps -/

theorem ld401b9d : LoadStep 0x401b9d .rax 0x447a68 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401b9d.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x98 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P02.write401b9d inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld401bad : LoadStep 0x401bad .rax 0x447a60 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bad.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x90 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P02.write401bad inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld401bbd : LoadStep 0x401bbd .rax 0x447a50 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bbd.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rax =
      memLoad s.external (s.regValue .rsp + (0x80 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P02.write401bbd inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem ld401bc5 : LoadStep 0x401bc5 .rcx 0x447a58 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bc5.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : u.regValue .rcx =
      memLoad s.external (s.regValue .rsp + (0x88 : BitVec 32).signExtend 64) 64 := eff.writes
  refine ⟨?_, fun b => (W4011a0P02.write401bc5 inv sel ip st).1 b (fun x => x)⟩
  rw [val, sp]; rfl

theorem st401ba5 : StoreStep 0x401ba5 .rax 0x447bc8 0x447a68 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401ba5.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rsp + (0x1f8 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x4479d0 : BitVec 64) + (0x1f8 : BitVec 32).signExtend 64 = 0x447bc8 := by decide
  rw [sp, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P02.write401ba5 inv sel ip st).1 _
      (misses' (lo := 0x447bc8) (by decide) (by decide) (by omega))⟩

theorem st401bb5 : StoreStep 0x401bb5 .rax 0x447bc0 0x447a60 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bb5.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rsp + (0x1f0 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x4479d0 : BitVec 64) + (0x1f0 : BitVec 32).signExtend 64 = 0x447bc0 := by decide
  rw [sp, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P02.write401bb5 inv sel ip st).1 _
      (misses' (lo := 0x447bc0) (by decide) (by decide) (by omega))⟩

theorem st401bcd : StoreStep 0x401bcd .rcx 0x447bb8 0x447a58 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bcd.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rsp + (0x1e8 : BitVec 32).signExtend 64) 64 =
      s.regValue .rcx := eff.writes
  have place : (0x4479d0 : BitVec 64) + (0x1e8 : BitVec 32).signExtend 64 = 0x447bb8 := by decide
  rw [sp, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P02.write401bcd inv sel ip st).1 _
      (misses' (lo := 0x447bb8) (by decide) (by decide) (by omega))⟩

theorem st401bd5 : StoreStep 0x401bd5 .rax 0x447bb0 0x447a50 := by
  intro h s w i u es inv sel ip st
  obtain ⟨eff, _⟩ := Census.F4011a0P02.row401bd5.step inv.endpoint.refined.machine sel ip st
  have sp := rsp_body inv sel (by rw [ip]; decide) (by rw [ip]; decide)
  have val : memLoad u.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 64 =
      s.regValue .rax := eff.writes
  have place : (0x4479d0 : BitVec 64) + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 := by decide
  rw [sp, place] at val
  exact ⟨val, Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff),
    fun k hk => (W4011a0P02.write401bd5 inv sel ip st).1 _
      (misses' (lo := 0x447bb0) (by decide) (by decide) (by omega))⟩

/-! ### The rows -/

def ld3Row : Row where
  anchors := [Span.at 0x401b9d]
  live := [⟨0x401ba5, 0x401ba5, []⟩]
  regs := [.rax]
  bytes := [(0x447a68, 0x447a70)]

def ld2Row : Row where
  anchors := [Span.at 0x401bad]
  live := [⟨0x401bb5, 0x401bb5, []⟩]
  regs := [.rax]
  bytes := [(0x447a60, 0x447a68)]

def ld0Row : Row where
  anchors := [Span.at 0x401bbd]
  live := [⟨0x401bc5, 0x401bd5, []⟩]
  regs := [.rax]
  bytes := [(0x447a50, 0x447a58)]

def ld1Row : Row where
  anchors := [Span.at 0x401bc5]
  live := [⟨0x401bcd, 0x401bcd, []⟩]
  regs := [.rcx]
  bytes := [(0x447a58, 0x447a60)]

def st3Row : Row where
  anchors := [Span.at 0x401ba5]
  live := [⟨0x401bad, 0x401bed, []⟩]
  bytes := [(0x447bc8, 0x447bd0), (0x447a68, 0x447a70)]

def st2Row : Row where
  anchors := [Span.at 0x401bb5]
  live := [⟨0x401bbd, 0x401bed, []⟩]
  bytes := [(0x447bc0, 0x447bc8), (0x447a60, 0x447a68)]

def st1Row : Row where
  anchors := [Span.at 0x401bcd]
  live := [⟨0x401bd5, 0x401bed, []⟩]
  bytes := [(0x447bb8, 0x447bc0), (0x447a58, 0x447a60)]

def st0Row : Row where
  anchors := [Span.at 0x401bd5]
  live := [⟨0x401bdd, 0x401bed, []⟩]
  bytes := [(0x447bb0, 0x447bb8), (0x447a50, 0x447a58)]

set_option maxRecDepth 65536

theorem ld3_l0 : liveOK ld3Row ⟨0x401ba5, 0x401ba5, []⟩ = true := by decide +kernel
theorem ld3_a0 : anchorOK (Span.at 0x401b9d) = true := by decide +kernel
theorem ld2_l0 : liveOK ld2Row ⟨0x401bb5, 0x401bb5, []⟩ = true := by decide +kernel
theorem ld2_a0 : anchorOK (Span.at 0x401bad) = true := by decide +kernel
theorem ld0_l0 : liveOK ld0Row ⟨0x401bc5, 0x401bd5, []⟩ = true := by decide +kernel
theorem ld0_a0 : anchorOK (Span.at 0x401bbd) = true := by decide +kernel
theorem ld1_l0 : liveOK ld1Row ⟨0x401bcd, 0x401bcd, []⟩ = true := by decide +kernel
theorem ld1_a0 : anchorOK (Span.at 0x401bc5) = true := by decide +kernel
theorem st3_l0 : liveOK st3Row ⟨0x401bad, 0x401bed, []⟩ = true := by decide +kernel
theorem st3_a0 : anchorOK (Span.at 0x401ba5) = true := by decide +kernel
theorem st2_l0 : liveOK st2Row ⟨0x401bbd, 0x401bed, []⟩ = true := by decide +kernel
theorem st2_a0 : anchorOK (Span.at 0x401bb5) = true := by decide +kernel
theorem st1_l0 : liveOK st1Row ⟨0x401bd5, 0x401bed, []⟩ = true := by decide +kernel
theorem st1_a0 : anchorOK (Span.at 0x401bcd) = true := by decide +kernel
theorem st0_l0 : liveOK st0Row ⟨0x401bdd, 0x401bed, []⟩ = true := by decide +kernel
theorem st0_a0 : anchorOK (Span.at 0x401bd5) = true := by decide +kernel

/-- A row with one live span and one anchor whose byte intervals are in the BSS. -/
theorem quiet_holds {r : Row} {p a : Span} (live : r.live = [p]) (anchors : r.anchors = [a])
    (inBss : r.bytes.all (fun b => decide (0x408000 ≤ b.1) && decide (b.2 ≤ 0x554728)) = true)
    (lp : liveOK r p = true) (la : anchorOK a = true) (hand : r.byHand = []) (dead : r.dead = [])
    (sys : noSys p = true) (crypto : noCrypto p = true)
    {h s w} (inv : Invariant installed h s w) : r.Holds h s :=
  Row.holds r (closed_one live anchors inBss lp la) (fun _ mem => by rw [hand] at mem; cases mem)
    (fun q mem => by
      rw [live, List.mem_singleton] at mem
      subst mem
      exact calls_quiet sys crypto)
    (fun _ mem => by rw [dead] at mem; cases mem) inv

theorem ld3_holds {h s w} (inv : Invariant installed h s w) : ld3Row.Holds h s :=
  quiet_holds rfl rfl (by decide) ld3_l0 ld3_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem ld2_holds {h s w} (inv : Invariant installed h s w) : ld2Row.Holds h s :=
  quiet_holds rfl rfl (by decide) ld2_l0 ld2_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem ld0_holds {h s w} (inv : Invariant installed h s w) : ld0Row.Holds h s :=
  quiet_holds rfl rfl (by decide) ld0_l0 ld0_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem ld1_holds {h s w} (inv : Invariant installed h s w) : ld1Row.Holds h s :=
  quiet_holds rfl rfl (by decide) ld1_l0 ld1_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem st3_holds {h s w} (inv : Invariant installed h s w) : st3Row.Holds h s :=
  quiet_holds rfl rfl (by decide) st3_l0 st3_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem st2_holds {h s w} (inv : Invariant installed h s w) : st2Row.Holds h s :=
  quiet_holds rfl rfl (by decide) st2_l0 st2_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem st1_holds {h s w} (inv : Invariant installed h s w) : st1Row.Holds h s :=
  quiet_holds rfl rfl (by decide) st1_l0 st1_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv
theorem st0_holds {h s w} (inv : Invariant installed h s w) : st0Row.Holds h s :=
  quiet_holds rfl rfl (by decide) st0_l0 st0_a0 rfl rfl (by decide +kernel) (by decide +kernel) inv

/-! ### The four qwords -/

/-- The span `[lo, hi]` with an empty chain, at `s`. -/
theorem on_one {r : Row} {lo hi : Nat} (mem : (⟨lo, hi, []⟩ : Span) ∈ r.live) {h : List Edge}
    {s : KernelState} (l : lo ≤ s.RIP.toNat) (u : s.RIP.toNat ≤ hi) :
    ∃ p ∈ r.live, onSpan h (ctxOf s) p :=
  ⟨_, mem, l, u, List.nil_prefix⟩

theorem q3 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401bed) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447a68 + k) = some v →
      Control.gateByte s (0x447bc8 + k) = some v := by
  have n : s.RIP.toNat = 0x401bed := by rw [pc]; rfl
  refine store_at (r := st3Row) rfl rfl
    (fun k hk => ⟨(0x447a68, 0x447a70), by simp [st3Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x447bc8, 0x447bd0), by simp [st3Row], by omega, by omega⟩) st3_holds ?_ st401ba5
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bad) (hi := 0x401bed) (by simp [st3Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x401ba5 := by rw [ip]; rfl
  exact load_at (r := ld3Row) rfl rfl (by simp [ld3Row])
    (fun k hk => ⟨(0x447a68, 0x447a70), by simp [ld3Row], by omega, by omega⟩) ld3_holds ld401b9d
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401ba5) (hi := 0x401ba5) (by simp [ld3Row]) (by omega) (by omega))

theorem q2 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401bed) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447a60 + k) = some v →
      Control.gateByte s (0x447bc0 + k) = some v := by
  have n : s.RIP.toNat = 0x401bed := by rw [pc]; rfl
  refine store_at (r := st2Row) rfl rfl
    (fun k hk => ⟨(0x447a60, 0x447a68), by simp [st2Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x447bc0, 0x447bc8), by simp [st2Row], by omega, by omega⟩) st2_holds ?_ st401bb5
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bbd) (hi := 0x401bed) (by simp [st2Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x401bb5 := by rw [ip]; rfl
  exact load_at (r := ld2Row) rfl rfl (by simp [ld2Row])
    (fun k hk => ⟨(0x447a60, 0x447a68), by simp [ld2Row], by omega, by omega⟩) ld2_holds ld401bad
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bb5) (hi := 0x401bb5) (by simp [ld2Row]) (by omega) (by omega))

theorem q1 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401bed) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447a58 + k) = some v →
      Control.gateByte s (0x447bb8 + k) = some v := by
  have n : s.RIP.toNat = 0x401bed := by rw [pc]; rfl
  refine store_at (r := st1Row) rfl rfl
    (fun k hk => ⟨(0x447a58, 0x447a60), by simp [st1Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x447bb8, 0x447bc0), by simp [st1Row], by omega, by omega⟩) st1_holds ?_ st401bcd
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bd5) (hi := 0x401bed) (by simp [st1Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x401bcd := by rw [ip]; rfl
  exact load_at (r := ld1Row) rfl rfl (by simp [ld1Row])
    (fun k hk => ⟨(0x447a58, 0x447a60), by simp [ld1Row], by omega, by omega⟩) ld1_holds ld401bc5
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bcd) (hi := 0x401bcd) (by simp [ld1Row]) (by omega) (by omega))

theorem q0 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401bed) :
    ∀ k < 8, ∀ v, Control.gateByte s (0x447a50 + k) = some v →
      Control.gateByte s (0x447bb0 + k) = some v := by
  have n : s.RIP.toNat = 0x401bed := by rw [pc]; rfl
  refine store_at (r := st0Row) rfl rfl
    (fun k hk => ⟨(0x447a50, 0x447a58), by simp [st0Row], by omega, by omega⟩)
    (fun k hk => ⟨(0x447bb0, 0x447bb8), by simp [st0Row], by omega, by omega⟩) st0_holds ?_ st401bd5
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bdd) (hi := 0x401bed) (by simp [st0Row]) (by omega) (by omega))
  intro h s w inv sel ip
  have n : s.RIP.toNat = 0x401bd5 := by rw [ip]; rfl
  exact load_at (r := ld0Row) rfl rfl (by simp [ld0Row])
    (fun k hk => ⟨(0x447a50, 0x447a58), by simp [ld0Row], by omega, by omega⟩) ld0_holds ld401bbd
    (by decide) (by decide) (by decide) inv sel (on_one (lo := 0x401bc5) (hi := 0x401bd5) (by simp [ld0Row]) (by omega) (by omega))

/-- **`SeedCopied`.** -/
theorem seedCopied : SeedCopied := by
  intro h q w inv sel pc j v read
  have lt := j.isLt
  by_cases a : j.val < 8
  · exact q0 inv sel pc j.val a v read
  by_cases b : j.val < 16
  · have e1 : 0x447a50 + j.val = 0x447a58 + (j.val - 8) := by omega
    have e2 : 0x447bb0 + j.val = 0x447bb8 + (j.val - 8) := by omega
    rw [e1] at read; rw [e2]
    exact q1 inv sel pc _ (by omega) v read
  by_cases c : j.val < 24
  · have e1 : 0x447a50 + j.val = 0x447a60 + (j.val - 16) := by omega
    have e2 : 0x447bb0 + j.val = 0x447bc0 + (j.val - 16) := by omega
    rw [e1] at read; rw [e2]
    exact q2 inv sel pc _ (by omega) v read
  · have e1 : 0x447a50 + j.val = 0x447a68 + (j.val - 24) := by omega
    have e2 : 0x447bb0 + j.val = 0x447bc8 + (j.val - 24) := by omega
    rw [e1] at read; rw [e2]
    exact q3 inv sel pc _ (by omega) v read

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
