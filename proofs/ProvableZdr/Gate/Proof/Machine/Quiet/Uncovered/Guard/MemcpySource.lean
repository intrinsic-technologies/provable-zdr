import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Proof.Sub.Kept.CopyWalkSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Regs
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc

/-! # memcpy's source window

The three `rep movs` of memcpy (`0x406807`, `0x406813`, `0x40681c`) read `[rsi, rsi + width)`.
`SrcInv`: at every reachable state, PID 1's visible context satisfies the clause of `table` at its
PC. Inside memcpy the clauses say that the bytes memcpy has still to read lie in one readable
window, the read-only data `[0x407000, 0x407318)` or the gate BSS `[0x408000, 0x554728)`
(`InWin`); at the callers they build that fact from the instructions that set `rsi` and `rdx`.
The walk is `Sub.Kept.LibStores.copy_invS`'s, with the earlier states of the history (`past`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace MemcpySrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept
open ProvableZdr.Gate.Contracts.Wire (MemcpyPlain MemcpyPart MemcpyRegs memcpyCarry memcpy_plain_step
  memcpy_step_registers memcpy_empty_registers memcpy_step_keeps)

/-! ## Windows and clauses -/

/-- `[a, a + n)` lies in the read-only data or in the gate BSS. -/
def InWin (a n : Nat) : Prop :=
  (0x407000 ≤ a ∧ a + n ≤ 0x407318) ∨ (0x408000 ≤ a ∧ a + n ≤ 0x554728)

instance (a n : Nat) : Decidable (InWin a n) := by unfold InWin; infer_instance

theorem InWin.shift {a n k : Nat} (w : InWin a n) (hk : k ≤ n) : InWin (a + k) (n - k) := by
  unfold InWin at *; omega

theorem InWin.mono {a n m : Nat} (w : InWin a n) (hm : m ≤ n) : InWin a m := by
  unfold InWin at *; omega

theorem InWin.small {a n : Nat} (w : InWin a n) : a + n ≤ 0x554728 := by
  unfold InWin at w; omega

def rv (c : ThreadContext) (r : X86.Syntax.Reg) : Nat := (c.get r).toNat

abbrev ctxOf (s : KernelState) : ThreadContext := ThreadContext.capture s

theorem rv_ctxOf (s : KernelState) (r : X86.Syntax.Reg) : rv (ctxOf s) r = (s.regValue r).toNat := by
  cases r <;> rfl

/-- The clause shapes. -/
inductive Cl
  | dx (n : Nat) | si (a : Nat) | win | win14
  | cmp | cnt | lead | subx | wcnt | words | rem | tail
  deriving DecidableEq

def Cl.Fact : Cl → ThreadContext → Prop
  | .dx n, c => rv c .rdx = n
  | .si a, c => rv c .rsi = a
  | .win, c => InWin (rv c .rsi) (rv c .rdx)
  | .win14, c => InWin (rv c .rsi) (rv c .r14)
  | .cmp, c => InWin (rv c .rsi) (rv c .rdx) ∧
      (StatusFlags.ofRFLAGS c.RFLAGS).CF = decide (rv c .rdx < rv c .r8)
  | .cnt, c => InWin (rv c .rsi) (rv c .rdx) ∧ rv c .r8 ≤ rv c .rdx
  | .lead, c => rv c .r8 ≤ rv c .rdx ∧ InWin (rv c .rsi) (rv c .rcx + (rv c .rdx - rv c .r8))
  | .subx, c => rv c .r8 ≤ rv c .rdx ∧ InWin (rv c .rsi) (rv c .rdx - rv c .r8)
  | .wcnt, c => InWin (rv c .rsi) (rv c .rdx) ∧ rv c .rcx = rv c .rdx
  | .words, c => InWin (rv c .rsi) (8 * rv c .rcx + rv c .rdx % 8)
  | .rem, c => InWin (rv c .rsi) (rv c .rdx % 8)
  | .tail, c => InWin (rv c .rsi) (rv c .rcx)

/-- The registers a caller-side clause reads. -/
def Cl.regs : Cl → List X86.Syntax.Reg
  | .dx _ => [.rdx] | .si _ => [.rsi] | .win => [.rsi, .rdx] | .win14 => [.rsi, .r14]
  | _ => [.rsi, .rdx, .rcx, .r8]

theorem Cl.congr {cl : Cl} (plain : cl ∈ [.win, .win14] ∨ (∃ n, cl = .dx n) ∨ ∃ a, cl = .si a)
    {c c' : ThreadContext} (same : ∀ r ∈ cl.regs, c'.get r = c.get r) (f : cl.Fact c) :
    cl.Fact c' := by
  rcases plain with m | ⟨n, rfl⟩ | ⟨a, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · simp only [Cl.Fact, rv, Cl.regs] at *
      rw [same .rsi (by simp), same .rdx (by simp)]; exact f
    · simp only [Cl.Fact, rv, Cl.regs] at *
      rw [same .rsi (by simp), same .r14 (by simp)]; exact f
  · simp only [Cl.Fact, rv, Cl.regs] at *
    rw [same .rdx (by simp)]; exact f
  · simp only [Cl.Fact, rv, Cl.regs] at *
    rw [same .rsi (by simp)]; exact f

/-- The caller-side clauses, which read only `Cl.regs`. -/
def Cl.plain : Cl → Bool
  | .dx _ | .si _ | .win | .win14 => true
  | _ => false

theorem Cl.plain_cases {cl : Cl} (p : cl.plain = true) :
    cl ∈ [.win, .win14] ∨ (∃ n, cl = .dx n) ∨ ∃ a, cl = .si a := by
  cases cl <;> simp [Cl.plain] at p ⊢

theorem get_ctxOf (s : KernelState) (r : X86.Syntax.Reg) : (ctxOf s).get r = s.regValue r := by
  cases r <;> rfl

/-! ## BitVec arithmetic -/

theorem toNat_add_small {x : BitVec 64} {j : Nat} (lt : x.toNat + j < 2 ^ 64) :
    (x + BitVec.ofNat 64 j).toNat = x.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt lt]

theorem toNat_sub_small {x y : BitVec 64} (le : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact le)]

theorem toNat_dec {x : BitVec 64} (nz : x ≠ 0) : (x - 1).toNat = x.toNat - 1 := by
  have pos : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with z | p
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using z)) nz
    · exact p
  rw [toNat_sub_small (by simp; omega)]
  simp

theorem toNat_shr3 (x : BitVec 64) : (x >>> 3).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_low3 (x : BitVec 64) :
    (((x.setWidth 32) &&& 7).setWidth 64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  have : (7 : BitVec 32).toNat = 2 ^ 3 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have lt : x.toNat % 2 ^ 32 % 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt lt, Nat.mod_mod_of_dvd _ (by decide)]

/-! ## The walk table -/

/-- The clause at each PC of the walk. -/
def table : List (Nat × Cl) := [
  -- memcpy callers in `gate_phase`: `rdx` and `rsi` set, then the CALL
  (0x40193f, .dx 0x41), (0x401942, .dx 0x41), (0x40194a, .win),
  (0x401be2, .dx 0x41), (0x401bea, .dx 0x41), (0x401bed, .win),
  (0x401bf8, .dx 0x61), (0x401c00, .dx 0x61), (0x401c08, .win),
  (0x401f23, .si 0x447bb8), (0x401f2b, .si 0x447bb8), (0x401f30, .win),
  (0x40266f, .si 0x447bb8), (0x402677, .si 0x447bb8), (0x40267c, .win),
  (0x402d28, .si 0x447b50), (0x402d30, .si 0x447b50), (0x402d35, .win),
  (0x403426, .dx 0x41), (0x403429, .dx 0x41), (0x40342c, .win),
  (0x40343f, .si 0x447ac8), (0x403444, .win),
  -- the CBOR `tstr`/`bstr` callers
  (0x402df2, .dx 9), (0x402df9, .win),
  (0x402e40, .dx 5), (0x402e47, .win),
  (0x402e5b, .si 0x4510c0), (0x402e63, .si 0x4510c0), (0x402e68, .win),
  (0x402e82, .dx 0xa), (0x402e89, .win),
  (0x402ea6, .si 0x447ac8), (0x402eab, .win),
  -- `tstr` (`0x4063b0`) and `bstr` (`0x406520`): the prologue, and the memcpy CALL
  (0x4063b0, .win), (0x4063b2, .win), (0x4063b4, .win), (0x4063b6, .win), (0x4063b7, .win),
  (0x4063b8, .win), (0x4063bb, .win14), (0x4063ed, .win14), (0x4063f0, .win),
  (0x406520, .win), (0x406522, .win), (0x406524, .win), (0x406526, .win), (0x406527, .win),
  (0x406528, .win), (0x40652b, .win14), (0x40655d, .win14), (0x406560, .win),
  -- memcpy
  (0x4067f0, .win), (0x4067f3, .win), (0x4067f6, .win), (0x4067f9, .win), (0x4067fd, .win),
  (0x406800, .cmp), (0x406804, .cnt), (0x406807, .lead), (0x406809, .subx), (0x40680c, .win),
  (0x40680f, .wcnt), (0x406813, .words), (0x406816, .rem), (0x406819, .win), (0x40681c, .tail)]

/-- The PCs of `table`. -/
def zone : List Nat := [
  0x40193f, 0x401942, 0x40194a, 0x401be2, 0x401bea, 0x401bed, 0x401bf8, 0x401c00, 0x401c08,
  0x401f23, 0x401f2b, 0x401f30, 0x40266f, 0x402677, 0x40267c, 0x402d28, 0x402d30, 0x402d35,
  0x403426, 0x403429, 0x40342c, 0x40343f, 0x403444, 0x402df2, 0x402df9, 0x402e40, 0x402e47,
  0x402e5b, 0x402e63, 0x402e68, 0x402e82, 0x402e89, 0x402ea6, 0x402eab, 0x4063b0, 0x4063b2,
  0x4063b4, 0x4063b6, 0x4063b7, 0x4063b8, 0x4063bb, 0x4063ed, 0x4063f0, 0x406520, 0x406522,
  0x406524, 0x406526, 0x406527, 0x406528, 0x40652b, 0x40655d, 0x406560, 0x4067f0, 0x4067f3,
  0x4067f6, 0x4067f9, 0x4067fd, 0x406800, 0x406804, 0x406807, 0x406809, 0x40680c, 0x40680f,
  0x406813, 0x406816, 0x406819, 0x40681c]

theorem zone_eq : table.map Prod.fst = zone := by decide

def Clause (pc : Nat) (ctx : ThreadContext) : Prop :=
  match table.lookup pc with
  | none => True
  | some cl => cl.Fact ctx

def SrcInv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Clause ctx.RIP.toNat ctx

/-- One step from the source `a` keeps the clauses. -/
def StepOkS (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    (∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before) →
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

/-! ## memcpy's steps -/

theorem plain_regs {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (op : MemcpyPlain) (pc : s.RIP = op.pc) :
    u.RIP = op.pc + BitVec.ofNat 64 op.bytes.length ∧
    u.regValue .rcx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).cx ∧
    u.regValue .rdx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).dx ∧
    u.regValue .rsi = (op.update (MemcpyRegs.read s) (memcpyCarry s)).si ∧
    u.regValue .r8 = (op.update (MemcpyRegs.read s) (memcpyCarry s)).r8 ∧
    (op = .cmp → memcpyCarry u = decide ((s.regValue .rdx).toNat < (s.regValue .r8).toNat)) := by
  obtain ⟨rip, _, regs, carry⟩ := memcpy_plain_step inv.endpoint.refined.machine active op pc i step
  exact ⟨rip, congrArg MemcpyRegs.cx regs, congrArg MemcpyRegs.dx regs,
    congrArg MemcpyRegs.si regs, congrArg MemcpyRegs.r8 regs, carry⟩

theorem bv_of {x : BitVec 64} {n : Nat} (e : x.toNat = n) (lt : n < 2 ^ 64 := by decide) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [e]
  simp [Nat.mod_eq_of_lt lt]

/-- A plain memcpy instruction at `a` (`op`), from clause `cl` to `cl'` at the next PC. -/
theorem plainStep (op : MemcpyPlain) {a : Nat} (n : Nat) (cl cl' : Cl) (hpc : op.pc = BitVec.ofNat 64 a)
    (hn : (op.pc + BitVec.ofNat 64 op.bytes.length).toNat = n := by decide)
    (look : table.lookup a = some cl := by decide) (lookN : table.lookup n = some cl' := by decide)
    (wk : ∀ (s u : KernelState), cl.Fact (ctxOf s) →
      u.regValue .rcx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).cx →
      u.regValue .rdx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).dx →
      u.regValue .rsi = (op.update (MemcpyRegs.read s) (memcpyCarry s)).si →
      u.regValue .r8 = (op.update (MemcpyRegs.read s) (memcpyCarry s)).r8 →
      (op = .cmp → memcpyCarry u = decide ((s.regValue .rdx).toNat < (s.regValue .r8).toNat)) →
      cl'.Fact (ctxOf u)) :
    StepOkS a := by
  intro h s w i u es inv _ active step pc _ c
  have spc : s.RIP = op.pc := (bv_of pc (by rw [← pc]; exact s.RIP.isLt)).trans hpc.symm
  obtain ⟨rip, cx, dx, si, r8, carry⟩ := plain_regs inv active step op spc
  exact land (by rw [rip]; exact hn) lookN (wk s u (source look c) cx dx si r8 carry)

/-- `win` to `win` through a plain instruction that keeps `rdx` and `rsi`. -/
private theorem keep_win (op : MemcpyPlain)
    (kd : ∀ r c, (op.update r c).dx = r.dx := by intro _ _; rfl)
    (ks : ∀ r c, (op.update r c).si = r.si := by intro _ _; rfl) :
    ∀ (s u : KernelState), Cl.win.Fact (ctxOf s) →
      u.regValue .rcx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).cx →
      u.regValue .rdx = (op.update (MemcpyRegs.read s) (memcpyCarry s)).dx →
      u.regValue .rsi = (op.update (MemcpyRegs.read s) (memcpyCarry s)).si →
      u.regValue .r8 = (op.update (MemcpyRegs.read s) (memcpyCarry s)).r8 →
      (op = .cmp → memcpyCarry u = decide ((s.regValue .rdx).toNat < (s.regValue .r8).toNat)) →
      Cl.win.Fact (ctxOf u) := by
  intro s u f _ dx si _ _
  rw [kd] at dx
  rw [ks] at si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [dx, si]
  exact f

theorem s_7f0 : StepOkS 0x4067f0 := plainStep .save 0x4067f3 .win .win rfl (wk := keep_win .save)
theorem s_7f3 : StepOkS 0x4067f3 := plainStep .low 0x4067f6 .win .win rfl (wk := keep_win .low)
theorem s_7f6 : StepOkS 0x4067f6 := plainStep .neg 0x4067f9 .win .win rfl (wk := keep_win .neg)
theorem s_7f9 : StepOkS 0x4067f9 := plainStep .align 0x4067fd .win .win rfl (wk := keep_win .align)

theorem s_7fd : StepOkS 0x4067fd := plainStep .cmp 0x406800 .win .cmp rfl (wk := by
  intro s u f _ dx si r8 carry
  simp only [MemcpyPlain.update, MemcpyRegs.read] at dx si r8
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  refine ⟨by rw [dx, si]; exact f, ?_⟩
  change memcpyCarry u = _
  rw [carry rfl, dx, r8])

theorem s_800 : StepOkS 0x406800 := plainStep .choose 0x406804 .cmp .cnt rfl (wk := by
  intro s u f _ dx si r8 _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at dx si r8
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  obtain ⟨win, cf⟩ := f
  change memcpyCarry s = _ at cf
  refine ⟨by rw [dx, si]; exact win, ?_⟩
  rw [r8, dx]
  cases hc : memcpyCarry s with
  | true =>
    simp only [ite_true]
    exact Nat.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [hc] at cf
    have := of_decide_eq_false cf.symm
    omega)

theorem s_804 : StepOkS 0x406804 := plainStep .leadCount 0x406807 .cnt .lead rfl (wk := by
  intro s u f cx dx si r8 _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at cx dx si r8
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [cx, dx, si, r8]
  refine ⟨f.2, ?_⟩
  have e : (s.regValue .r8).toNat + ((s.regValue .rdx).toNat - (s.regValue .r8).toNat) =
      (s.regValue .rdx).toNat := by omega
  rw [e]
  exact f.1)

theorem s_809 : StepOkS 0x406809 := plainStep .subtract 0x40680c .subx .win rfl (wk := by
  intro s u f _ dx si _ _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at dx si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [dx, si, toNat_sub_small f.1]
  exact f.2)

theorem s_80c : StepOkS 0x40680c := plainStep .wordCount 0x40680f .win .wcnt rfl (wk := by
  intro s u f cx dx si _ _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at cx dx si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [cx, dx, si]
  exact ⟨f, rfl⟩)

theorem s_80f : StepOkS 0x40680f := plainStep .divide 0x406813 .wcnt .words rfl (wk := by
  intro s u f cx dx si _ _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at cx dx si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [cx, dx, si, toNat_shr3, f.2]
  have e : 8 * ((s.regValue .rdx).toNat / 8) + (s.regValue .rdx).toNat % 8 =
      (s.regValue .rdx).toNat := Nat.div_add_mod _ _
  rw [e]
  exact f.1)

theorem s_816 : StepOkS 0x406816 := plainStep .remainder 0x406819 .rem .win rfl (wk := by
  intro s u f _ dx si _ _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at dx si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [dx, si, toNat_low3]
  exact f)

theorem s_819 : StepOkS 0x406819 := plainStep .tailCount 0x40681c .win .tail rfl (wk := by
  intro s u f cx _ si _ _
  simp only [MemcpyPlain.update, MemcpyRegs.read] at cx si
  simp only [Cl.Fact, rv_ctxOf] at f ⊢
  rw [cx, si]
  exact f)

/-- One step of a `rep movs` of memcpy. -/
theorem rep_cases {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (p : MemcpyPart) (pc : s.RIP = p.pc)
    (room : s.regValue .rcx ≠ 0 → (s.regValue .rsi).toNat + p.width < 2 ^ 64) :
    u.regValue .rdx = s.regValue .rdx ∧ u.regValue .r8 = s.regValue .r8 ∧
    ((s.regValue .rcx = 0 ∧ u.regValue .rsi = s.regValue .rsi ∧ u.RIP = p.next) ∨
     (s.regValue .rcx ≠ 0 ∧ (u.regValue .rsi).toNat = (s.regValue .rsi).toNat + p.width ∧
      (u.regValue .rcx).toNat = (s.regValue .rcx).toNat - 1 ∧
      u.RIP = if (u.regValue .rcx).toNat = 0 then p.next else p.pc)) := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, dxk, r8k⟩ := memcpy_step_keeps m active p pc i step
  refine ⟨dxk, r8k, ?_⟩
  by_cases z : s.regValue .rcx = 0
  · obtain ⟨si, _, _, rip⟩ := memcpy_empty_registers m active p pc i step z
    exact .inl ⟨z, si, rip⟩
  · obtain ⟨si, _, cx, rip⟩ := memcpy_step_registers m active p pc i step z
    have si' : u.regValue .rsi = s.regValue .rsi + BitVec.ofNat 64 p.width := si
    have cx' : u.regValue .rcx = s.regValue .rcx - 1 := cx
    have cxn : (u.regValue .rcx).toNat = (s.regValue .rcx).toNat - 1 := by
      rw [cx']; exact toNat_dec z
    refine .inr ⟨z, by rw [si']; exact toNat_add_small (room z), cxn, ?_⟩
    rw [rip]
    have iff : (rcx.read s - 1 = 0) ↔ (u.regValue .rcx).toNat = 0 := by
      change s.regValue .rcx - 1 = 0 ↔ _
      rw [← cx']
      constructor
      · intro e; rw [e]; rfl
      · intro e; exact BitVec.eq_of_toNat_eq (by simpa using e)
    by_cases last : (u.regValue .rcx).toNat = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (iff.mpr last)), ite_eq_left_of_eq_true _ _ (eq_true last)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt iff.mp last)), ite_eq_right_of_eq_false _ _ (eq_false last)]

theorem s_807 : StepOkS 0x406807 := by
  intro h s w i u es inv _ active step pc _ c
  have spc : s.RIP = MemcpyPart.lead.pc := bv_of pc
  have f : Cl.lead.Fact (ctxOf s) := source (by decide) c
  simp only [Cl.Fact, rv_ctxOf] at f
  have sm := f.2.small
  obtain ⟨dx, r8, cases⟩ := rep_cases inv active step .lead spc (fun _ => by
    change _ + 1 < _; omega)
  rcases cases with ⟨z, si, rip⟩ | ⟨z, si, cx, rip⟩
  · refine land (n := 0x406809) (cl := .subx) (by rw [rip]; rfl) (by decide) ?_
    simp only [Cl.Fact, rv_ctxOf]
    rw [dx, r8, si]
    rw [z] at f
    simpa using f
  · have pos : 0 < (s.regValue .rcx).toNat := by
      rcases Nat.eq_zero_or_pos (s.regValue .rcx).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) z
      · exact e
    have sh := f.2.shift (k := 1) (by omega)
    have si1 : (u.regValue .rsi).toNat = (s.regValue .rsi).toNat + 1 := si
    by_cases last : (u.regValue .rcx).toNat = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true last)] at rip
      refine land (n := 0x406809) (cl := .subx) (by rw [rip]; rfl) (by decide) ?_
      simp only [Cl.Fact, rv_ctxOf]
      rw [dx, r8, si1]
      refine ⟨f.1, ?_⟩
      have e : (s.regValue .rcx).toNat + ((s.regValue .rdx).toNat - (s.regValue .r8).toNat) - 1 =
          (s.regValue .rdx).toNat - (s.regValue .r8).toNat := by omega
      rw [← e]; exact sh
    · rw [ite_eq_right_of_eq_false _ _ (eq_false last)] at rip
      refine land (n := 0x406807) (cl := .lead) (by rw [rip]; rfl) (by decide) ?_
      simp only [Cl.Fact, rv_ctxOf]
      rw [dx, r8, si1, cx]
      refine ⟨f.1, ?_⟩
      have e : (s.regValue .rcx).toNat + ((s.regValue .rdx).toNat - (s.regValue .r8).toNat) - 1 =
          (s.regValue .rcx).toNat - 1 + ((s.regValue .rdx).toNat - (s.regValue .r8).toNat) := by
        omega
      rw [← e]; exact sh

theorem s_813 : StepOkS 0x406813 := by
  intro h s w i u es inv _ active step pc _ c
  have spc : s.RIP = MemcpyPart.words.pc := bv_of pc
  have f : Cl.words.Fact (ctxOf s) := source (by decide) c
  simp only [Cl.Fact, rv_ctxOf] at f
  have sm := f.small
  obtain ⟨dx, _, cases⟩ := rep_cases inv active step .words spc (fun z => by
    have : 0 < (s.regValue .rcx).toNat := by
      rcases Nat.eq_zero_or_pos (s.regValue .rcx).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) z
      · exact e
    change _ + 8 < _; omega)
  rcases cases with ⟨z, si, rip⟩ | ⟨z, si, cx, rip⟩
  · refine land (n := 0x406816) (cl := .rem) (by rw [rip]; rfl) (by decide) ?_
    simp only [Cl.Fact, rv_ctxOf]
    rw [dx, si]
    rw [z] at f
    simpa using f
  · have pos : 0 < (s.regValue .rcx).toNat := by
      rcases Nat.eq_zero_or_pos (s.regValue .rcx).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) z
      · exact e
    have sh := f.shift (k := 8) (by omega)
    have si8 : (u.regValue .rsi).toNat = (s.regValue .rsi).toNat + 8 := si
    by_cases last : (u.regValue .rcx).toNat = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true last)] at rip
      refine land (n := 0x406816) (cl := .rem) (by rw [rip]; rfl) (by decide) ?_
      simp only [Cl.Fact, rv_ctxOf]
      rw [dx, si8]
      have e : 8 * (s.regValue .rcx).toNat + (s.regValue .rdx).toNat % 8 - 8 =
          (s.regValue .rdx).toNat % 8 := by omega
      rw [← e]; exact sh
    · rw [ite_eq_right_of_eq_false _ _ (eq_false last)] at rip
      refine land (n := 0x406813) (cl := .words) (by rw [rip]; rfl) (by decide) ?_
      simp only [Cl.Fact, rv_ctxOf]
      rw [dx, si8, cx]
      have e : 8 * (s.regValue .rcx).toNat + (s.regValue .rdx).toNat % 8 - 8 =
          8 * ((s.regValue .rcx).toNat - 1) + (s.regValue .rdx).toNat % 8 := by omega
      rw [← e]; exact sh

theorem s_81c : StepOkS 0x40681c := by
  intro h s w i u es inv _ active step pc _ c
  have spc : s.RIP = MemcpyPart.tail.pc := bv_of pc
  have f : Cl.tail.Fact (ctxOf s) := source (by decide) c
  simp only [Cl.Fact, rv_ctxOf] at f
  have sm := f.small
  obtain ⟨_, _, cases⟩ := rep_cases inv active step .tail spc (fun z => by
    have : 0 < (s.regValue .rcx).toNat := by
      rcases Nat.eq_zero_or_pos (s.regValue .rcx).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) z
      · exact e
    change _ + 1 < _; omega)
  have off : ∀ {n : Nat}, u.RIP.toNat = n → table.lookup n = none → Clause u.RIP.toNat (ctxOf u) := by
    intro n e none'
    unfold Clause
    rw [e, none']
    trivial
  rcases cases with ⟨_, _, rip⟩ | ⟨z, si, cx, rip⟩
  · exact off (n := 0x40681e) (by rw [rip]; rfl) (by decide)
  · by_cases last : (u.regValue .rcx).toNat = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true last)] at rip
      exact off (n := 0x40681e) (by rw [rip]; rfl) (by decide)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false last)] at rip
      have pos : 0 < (s.regValue .rcx).toNat := by
        rcases Nat.eq_zero_or_pos (s.regValue .rcx).toNat with e | e
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) z
        · exact e
      have sh := f.shift (k := 1) (by omega)
      have si1 : (u.regValue .rsi).toNat = (s.regValue .rsi).toNat + 1 := si
      refine land (n := 0x40681c) (cl := .tail) (by rw [rip]; rfl) (by decide) ?_
      simp only [Cl.Fact, rv_ctxOf]
      rw [si1, cx]
      exact sh

/-! ## The callers -/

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

/-- The one successor of each source outside memcpy: a fall-through or a CALL target. -/
def nexts : List (Nat × Nat) := [
  (0x40193a, 0x40193f), (0x40193f, 0x401942), (0x401942, 0x40194a), (0x40194a, 0x4067f0),
  (0x401bdd, 0x401be2), (0x401be2, 0x401bea), (0x401bea, 0x401bed), (0x401bed, 0x4067f0),
  (0x401bf3, 0x401bf8), (0x401bf8, 0x401c00), (0x401c00, 0x401c08), (0x401c08, 0x4067f0),
  (0x401f1b, 0x401f23), (0x401f23, 0x401f2b), (0x401f2b, 0x401f30), (0x401f30, 0x4067f0),
  (0x402667, 0x40266f), (0x40266f, 0x402677), (0x402677, 0x40267c), (0x40267c, 0x4067f0),
  (0x402d20, 0x402d28), (0x402d28, 0x402d30), (0x402d30, 0x402d35), (0x402d35, 0x4067f0),
  (0x403421, 0x403426), (0x403426, 0x403429), (0x403429, 0x40342c), (0x40342c, 0x4067f0),
  (0x403437, 0x40343f), (0x40343f, 0x403444), (0x403444, 0x4067f0),
  (0x40309a, 0x4067f0),
  (0x402ded, 0x402df2), (0x402df2, 0x402df9), (0x402df9, 0x4063b0),
  (0x402e3b, 0x402e40), (0x402e40, 0x402e47), (0x402e47, 0x4063b0),
  (0x402e54, 0x402e5b), (0x402e5b, 0x402e63), (0x402e63, 0x402e68), (0x402e68, 0x406520),
  (0x402e7d, 0x402e82), (0x402e82, 0x402e89), (0x402e89, 0x4063b0),
  (0x402e9e, 0x402ea6), (0x402ea6, 0x402eab), (0x402eab, 0x406520),
  (0x4063b0, 0x4063b2), (0x4063b2, 0x4063b4), (0x4063b4, 0x4063b6), (0x4063b6, 0x4063b7),
  (0x4063b7, 0x4063b8), (0x4063b8, 0x4063bb), (0x4063ea, 0x4063ed), (0x4063ed, 0x4063f0),
  (0x4063f0, 0x4067f0),
  (0x406520, 0x406522), (0x406522, 0x406524), (0x406524, 0x406526), (0x406526, 0x406527),
  (0x406527, 0x406528), (0x406528, 0x40652b), (0x40655a, 0x40655d), (0x40655d, 0x406560),
  (0x406560, 0x4067f0)]

def succIs (n : Nat) (k : StepKind) : Bool :=
  match k with
  | .ord _ (.fall x) => x.toNat == n
  | .ord _ (.callDirect x) => x.toNat == n
  | .ord _ (.callIndirect x) => x.toNat == n
  | _ => false

def nextOK (p : BitVec 64 × StepKind) : Bool :=
  match nexts.lookup p.1.toNat with
  | none => true
  | some n => succIs n p.2

set_option maxRecDepth 65536 in
theorem nexts_ok : All.allEntries.all nextOK = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem nexts_reached : nexts.all (fun p => ReleasePC.reached p.1) = true := by decide +kernel

set_option maxRecDepth 65536 in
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
    | callDirect x => simp only [succIs, beq_iff_eq] at c; rw [next.1]; exact c
    | callIndirect x => simp only [succIs, beq_iff_eq] at c; rw [next.1]; exact c
    | _ => simp [succIs] at c

/-- A step into a clause established by the step itself. -/
theorem valS {a n : Nat} {cl' : Cl} (nx : nexts.lookup a = some n := by decide)
    (lookN : table.lookup n = some cl' := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
      (∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before) →
      Clause a (ctxOf s) → cl'.Fact (ctxOf u)) : StepOkS a :=
  fun inv sf active step pc past c =>
    land (next_of nx inv active pc step) lookN (move inv sf active step pc past c)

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

/-- The clause at `a` and at `n` is the same caller-side clause, whose registers `a` keeps. -/
def keepOK (a n : Nat) : Bool :=
  match table.lookup a, table.lookup n with
  | some cl, some cl' => cl == cl' && cl.plain && cl.regs.all (keeps a)
  | _, _ => false

/-- An instruction that keeps the registers of a caller-side clause. -/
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
        (Cl.congr (Cl.plain_cases plain) (c := ctxOf s) ?_ (source la c))
      intro r mem
      rw [get_ctxOf, get_ctxOf]
      exact kept (regs r mem) inv active pc step

/-- `gate_phase`'s stack pointer. -/
theorem rspPhase {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext sel.1 sel.2) (.inl ⟨lo, hi⟩))

/-- `mov $imm,%edx` from outside the walk. -/
theorem dxImmS (row : FastEffectSite) {a : Nat} (n imm : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      (u.regValue .rdx).toNat = imm := by
      intro s u b e; have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some (.dx imm) := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ _
    simp only [Cl.Fact, rv_ctxOf]
    exact wr (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1)

/-- `lea d(%rsp),%rsi` from outside the walk, in `gate_phase`'s frame. -/
theorem siLeaS (row : FastEffectSite) {a : Nat} (n d v : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rsi = s.regValue .rsp + BitVec.ofNat 64 d := by
      intro s u b e; have w : u.regValue .rsi = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some (.si v) := by decide)
    (inPhase : 0x4011b1 ≤ a ∧ a ≤ 0x4057e4 := by decide)
    (val : (0x4479d0 + BitVec.ofNat 64 d : BitVec 64).toNat = v := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ _
    simp only [Cl.Fact, rv_ctxOf]
    rw [wr (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1,
      rspPhase inv active (by omega) (by omega)]
    exact val)

/-- `lea d(%rsp),%rsi` after `rdx = k`. -/
theorem winLeaS (row : FastEffectSite) {a : Nat} (n d k : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rsi = s.regValue .rsp + BitVec.ofNat 64 d := by
      intro s u b e; have w : u.regValue .rsi = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (keep : keeps a .rdx = true := by decide +kernel)
    (look : table.lookup a = some (.dx k) := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win := by decide)
    (inPhase : 0x4011b1 ≤ a ∧ a ≤ 0x4057e4 := by decide)
    (ok : InWin (0x4479d0 + BitVec.ofNat 64 d : BitVec 64).toNat k := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ c
    have f : Cl.Fact (.dx k) (ctxOf s) := source look c
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [wr (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1,
      rspPhase inv active (by omega) (by omega),
      kept keep inv active pc step, f]
    exact ok)

/-- `mov $imm,%edx` after `rsi = v`. -/
theorem winDxS (row : FastEffectSite) {a : Nat} (n v imm : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      (u.regValue .rdx).toNat = imm := by
      intro s u b e; have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (keep : keeps a .rsi = true := by decide +kernel)
    (look : table.lookup a = some (.si v) := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win := by decide)
    (ok : InWin v imm := by decide) (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ c
    have f : Cl.Fact (.si v) (ctxOf s) := source look c
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [wr (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1,
      kept keep inv active pc step, f]
    exact ok)

/-- `mov $imm,%rsi` after `rdx = k`. -/
theorem winSiS (row : FastEffectSite) {a : Nat} (n k imm : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      (u.regValue .rsi).toNat = imm := by
      intro s u b e; have w : u.regValue .rsi = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (keep : keeps a .rdx = true := by decide +kernel)
    (look : table.lookup a = some (.dx k) := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win := by decide)
    (ok : InWin imm k := by decide) (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ c
    have f : Cl.Fact (.dx k) (ctxOf s) := source look c
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [wr (row.step inv.endpoint.refined.machine active ((bv_of pc lt).trans pcEq.symm) step).1,
      kept keep inv active pc step, f]
    exact ok)

/-- `mov %rdx,%r14` in the `tstr`/`bstr` prologue. -/
theorem win14S (row : GateEffectSite) {a : Nat} (n : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .r14 = s.regValue .rdx := by
      intro s u b e; have w : u.regValue .r14 = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (keep : keeps a .rsi = true := by decide +kernel)
    (look : table.lookup a = some .win := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win14 := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ c
    have f : Cl.Fact .win (ctxOf s) := source look c
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [wr (PhaseSrc.effectAt row inv active step ((bv_of pc lt).trans pcEq.symm)),
      kept keep inv active pc step]
    exact f)

/-- `mov %r14,%rdx` before the memcpy CALL of `tstr`/`bstr`. -/
theorem winRdxS (row : GateEffectSite) {a : Nat} (n : Nat)
    (wr : ∀ {s u : KernelState} {b}, (row.effect (attemptState s b)).Holds s u →
      u.regValue .rdx = s.regValue .r14 := by
      intro s u b e; have w : u.regValue .rdx = _ := e.writes; rw [w]; rfl)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl)
    (keep : keeps a .rsi = true := by decide +kernel)
    (look : table.lookup a = some .win14 := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win := by decide)
    (lt : a < 2 ^ 64 := by decide) : StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv _ active step pc _ c
    have f : Cl.Fact .win14 (ctxOf s) := source look c
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [wr (PhaseSrc.effectAt row inv active step ((bv_of pc lt).trans pcEq.symm)),
      kept keep inv active pc step]
    exact f)

/-! ### Kept-since rows of the callers -/

/-- `r12 = rsp + 0xf8` from the `lea` at `0x40143f` over the attest retry loop (as
`Sub.AttestIoctl.Key.r12Row`). -/
def r12KeyRow : Row where
  anchors := [Span.at 0x40143f]
  live := [⟨0x401447, 0x401dba, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.r12]

/-- `r14 = rbx + 0x3080` from the `lea` at `0x401dd2` to `mov %r14,%rsi` at `0x403429`. -/
def r14Row : Row where
  anchors := [Span.at 0x401dd2]
  live := [⟨0x401dd9, 0x4028cd, []⟩, ⟨0x40341a, 0x403429, []⟩,
    ⟨0x4067f0, 0x40681e, [0x401f30]⟩, ⟨0x4067f0, 0x40681e, [0x40267c]⟩]
  regs := [.r14]

/-- `tstr`: `r15 = rsi` and `r14` from `mov %rsi,%r15` at `0x4063bb` to `0x4063ea`. -/
def tstrRow : Row where
  anchors := [Span.at 0x4063bb]
  live := [⟨0x4063be, 0x4063cd, []⟩, ⟨0x4063d3, 0x4063ea, []⟩, ⟨0x406410, 0x406516, [0x4063c6]⟩]
  regs := [.r14, .r15]

/-- `bstr`: the same from `0x40652b` to `0x40655a`. -/
def bstrRow : Row where
  anchors := [Span.at 0x40652b]
  live := [⟨0x40652e, 0x40653d, []⟩, ⟨0x406543, 0x40655a, []⟩, ⟨0x406410, 0x406516, [0x406536]⟩]
  regs := [.r14, .r15]

set_option maxRecDepth 65536 in
theorem r12Key_closed : r12KeyRow.closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem r14_closed : r14Row.closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem tstr_closed : tstrRow.closed = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem bstr_closed : bstrRow.closed = true := by decide +kernel

/-- The anchor edge of a one-anchor row without `returns`. -/
theorem atAnchor {r : Row} {a : Nat} (anchors : r.anchors = [Span.at a]) (returns : r.returns = [])
    {h0 : List Edge} {e0 : Edge} (anch : r.Anchored h0 e0) (small : a < 2 ^ 64 := by decide) :
    e0.before.RIP = BitVec.ofNat 64 a := by
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · rw [anchors, List.mem_singleton] at pmem
    subst pmem
    exact PhaseSrc.pc_of_at rfl rfl lo hi small
  · rw [returns] at pmem
    cases pmem

theorem here_ctx {s : KernelState} (sel : Control.selected s) : Here s (ctxOf s) :=
  .inl (Control.activeContext sel.1 sel.2)

/-- `r12 = 0x447ac8` on the attest retry loop. -/
theorem r12_key {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (lo : 0x401447 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x401dba) :
    s.regValue .r12 = 0x447ac8 := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec0, sel0, anch0, regs0, _⟩ :=
    Row.holds_regs_src r12KeyRow r12Key_closed (fun _ m => by simp [r12KeyRow] at m) rfl
      (fun _ m => by simp [r12KeyRow] at m) inv sf (ctxOf s) (here_ctx active)
      ⟨_, List.mem_cons_self, lo, hi, List.nil_prefix⟩
  have at_ : e0.before.RIP = BitVec.ofNat 64 0x40143f := atAnchor rfl rfl anch0
  have w : e0.after.regValue .r12 = e0.before.regValue .rsp + 0xf8 := by
    have w : e0.after.regValue .r12 = _ :=
      (PhaseSrc.effectAt F4011a0P00.row40143f inv0 sel0 (PhaseSrc.anchor_step inv eq dec0) at_).writes
    rw [w]; rfl
  have sp := rspPhase inv0 sel0 (by rw [at_]; decide) (by rw [at_]; decide)
  rw [← get_ctxOf, regs0 .r12 (by simp [r12KeyRow]), w, sp]
  rfl

/-- `r14 = 0x4510c0` at `0x403429`. -/
theorem r14_at {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP.toNat = 0x403429) :
    s.regValue .r14 = 0x4510c0 := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec0, sel0, anch0, regs0, _⟩ :=
    Row.holds_regs_src r14Row r14_closed (fun _ m => by simp [r14Row] at m) rfl
      (fun _ m => by simp [r14Row] at m) inv sf (ctxOf s) (here_ctx active)
      ⟨⟨0x40341a, 0x403429, []⟩, by simp [r14Row], by show 0x40341a ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x403429; omega, List.nil_prefix⟩
  have at_ : e0.before.RIP = BitVec.ofNat 64 0x401dd2 := atAnchor rfl rfl anch0
  have w : e0.after.regValue .r14 = e0.before.regValue .rbx + 0x3080 := by
    have w : e0.after.regValue .r14 = _ :=
      (F4011a0P03.row401dd2.step inv0.endpoint.refined.machine sel0 at_
        (PhaseSrc.anchor_step inv eq dec0)).1.writes
    rw [w]; rfl
  have rbx : (ctxOf e0.before).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) _ (here_ctx sel0)
      ⟨⟨0x401dc5, 0x402bd1, []⟩, by decide,
        by show 0x401dc5 ≤ e0.before.RIP.toNat; rw [at_]; decide,
        by show e0.before.RIP.toNat ≤ 0x402bd1; rw [at_]; decide, List.nil_prefix⟩
  rw [get_ctxOf] at rbx
  rw [← get_ctxOf, regs0 .r14 (by simp [r14Row]), w, rbx]
  rfl

/-- `r15` and `r14` at the end of the `tstr`/`bstr` header path: `rsi` and `r14` at the anchor,
where the clause `win14` held. -/
theorem fromAnchor {row : Row} {anchorRow : GateEffectSite} {a : Nat}
    (closed : row.closed = true) (anchors : row.anchors = [Span.at a]) (returns : row.returns = [])
    (byHand : row.byHand = []) (bytes : row.bytes = []) (dead : row.dead = [])
    (regsR : row.regs = [.r14, .r15]) (pcEq : anchorRow.pc = BitVec.ofNat 64 a := by rfl)
    (wr : ∀ {s u : KernelState} {b}, (anchorRow.effect (attemptState s b)).Holds s u →
      u.regValue .r15 = s.regValue .rsi := by
      intro s u b e; have w : u.regValue .r15 = _ := e.writes; rw [w]; rfl)
    (regs : regsAt a = some [.r15] := by decide +kernel)
    (look : table.lookup a = some .win14 := by decide) (lt : a < 2 ^ 64 := by decide)
    {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    {p : Span} (pmem : p ∈ row.live) (on : onSpan h (ctxOf s) p)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before) :
    InWin (s.regValue .r15).toNat (s.regValue .r14).toNat := by
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec0, sel0, anch0, regs0, _⟩ :=
    Row.holds_regs_src row closed (fun _ m => by rw [byHand] at m; cases m) bytes
      (fun _ m => by rw [dead] at m; cases m) inv sf (ctxOf s) (here_ctx active) ⟨p, pmem, on⟩
  have at_ : e0.before.RIP = BitVec.ofNat 64 a := atAnchor anchors returns anch0 lt
  have step0 := PhaseSrc.anchor_step inv eq dec0
  have c0 : Cl.win14.Fact (ctxOf e0.before) := by
    have c := past eq (ctxOf e0.before) (Control.activeContext sel0.1 sel0.2)
    have rip0 : (ctxOf e0.before).RIP.toNat = a := by
      change e0.before.RIP.toNat = a
      rw [at_]
      exact Nat.mod_eq_of_lt lt
    rw [rip0] at c
    exact source look c
  have r15e := wr (PhaseSrc.effectAt anchorRow inv0 sel0 step0 (at_.trans pcEq.symm))
  have r14e : e0.after.regValue .r14 = e0.before.regValue .r14 :=
    regSpec_of_regsAt regs inv0 sel0 (by rw [at_]; exact Nat.mod_eq_of_lt lt) step0 .r14
      (by decide)
  have r15s : s.regValue .r15 = e0.after.regValue .r15 := by
    rw [← get_ctxOf]; exact regs0 .r15 (by rw [regsR]; simp)
  have r14s : s.regValue .r14 = e0.after.regValue .r14 := by
    rw [← get_ctxOf]; exact regs0 .r14 (by rw [regsR]; simp)
  simp only [Cl.Fact, rv_ctxOf] at c0
  rw [r15s, r14s, r15e, r14e]
  exact c0

/-- `mov %r15,%rsi` at the end of the `tstr`/`bstr` header path. -/
theorem win15S (stepRow anchorRow : GateEffectSite) {row : Row} {a b : Nat} (n : Nat)
    (closed : row.closed = true) (anchors : row.anchors = [Span.at b]) (span : ⟨a - 0x17, a, []⟩ ∈ row.live)
    (wr : ∀ {s u : KernelState} {c}, (stepRow.effect (attemptState s c)).Holds s u →
      u.regValue .rsi = s.regValue .r15 := by
      intro s u c e; have w : u.regValue .rsi = _ := e.writes; rw [w]; rfl)
    (wrB : ∀ {s u : KernelState} {c}, (anchorRow.effect (attemptState s c)).Holds s u →
      u.regValue .r15 = s.regValue .rsi := by
      intro s u c e; have w : u.regValue .r15 = _ := e.writes; rw [w]; rfl)
    (pcEq : stepRow.pc = BitVec.ofNat 64 a := by rfl) (pcB : anchorRow.pc = BitVec.ofNat 64 b := by rfl)
    (regs : regsAt a = some [.rsi] := by decide +kernel)
    (regsB : regsAt b = some [.r15] := by decide +kernel)
    (lookB : table.lookup b = some .win14 := by decide)
    (nx : nexts.lookup a = some n := by decide) (lookN : table.lookup n = some .win14 := by decide)
    (shape : row.returns = [] ∧ row.byHand = [] ∧ row.bytes = [] ∧ row.dead = [] ∧
      row.regs = [.r14, .r15] := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (lt : a < 2 ^ 64 := by decide) (ltB : b < 2 ^ 64 := by decide) (big : 0x17 ≤ a := by decide) :
    StepOkS a :=
  valS nx lookN (by
    intro h s w i u es inv sf active step pc past _
    have f := fromAnchor (anchorRow := anchorRow) closed anchors shape.1 shape.2.1 shape.2.2.1
      shape.2.2.2.1 shape.2.2.2.2 (pcEq := pcB) (wr := wrB) (regs := regsB) (look := lookB) (lt := ltB)
      (inv := inv) (sf := sf) (active := active) (pmem := span)
      (on := ⟨by show a - 0x17 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ a; omega,
        List.nil_prefix⟩) (past := past)
    simp only [Cl.Fact, rv_ctxOf]
    rw [wr (PhaseSrc.effectAt stepRow inv active step ((bv_of pc lt).trans pcEq.symm)),
      regSpec_of_regsAt regs inv active pc step .r14 (by decide)]
    exact f)

/-! ### The steps -/

/-- The one fact the walk takes: at the memcpy CALL at `0x40309a`, the CBOR byte string that
`Dec::bstr_max` returned (`rsi`, length `rdx`) lies in the read-only data or the gate BSS. It is a
fact about the decoder state `{ptr, len, pos}`. -/
def DecodedSlice : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = 0x40309a → InWin (s.regValue .rsi).toNat (s.regValue .rdx).toNat

theorem s_09a (dec : DecodedSlice) : StepOkS 0x40309a :=
  valS (n := 0x4067f0) (cl' := .win) (move := by
    intro h s w i u es inv sf active step pc _ _
    have f := dec inv sf active pc
    have k : RegSpec 0x40309a [.rsp] := regSpec_of_regsAt (by decide +kernel)
    simp only [Cl.Fact, rv_ctxOf]
    rw [k inv active pc step .rsi (by decide), k inv active pc step .rdx (by decide)]
    exact f)

theorem s_e54 : StepOkS 0x402e54 :=
  valS (n := 0x402e5b) (cl' := .si 0x4510c0) (move := by
    intro h s w i u es inv sf active step pc _ _
    have w : u.regValue .rsi = s.regValue .rbx + 0x3080 := by
      have w : u.regValue .rsi = _ :=
        (F4011a0P07.row402e54.step inv.endpoint.refined.machine active (bv_of pc) step).1.writes
      rw [w]; rfl
    have rbx : (ctxOf s).get .rbx = 0x44e040 :=
      Session.Src.rbx_at _ (Nat.le_refl _) inv sf _ (here_ctx active)
        ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide, by show 0x402bdf ≤ s.RIP.toNat; omega,
          by show s.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    rw [get_ctxOf] at rbx
    simp only [Cl.Fact, rv_ctxOf]
    rw [w, rbx]
    rfl)

theorem s_bea : StepOkS 0x401bea :=
  valS (n := 0x401bed) (cl' := .win) (move := by
    intro h s w i u es inv sf active step pc _ c
    have f : Cl.Fact (.dx 0x41) (ctxOf s) := source (by decide) c
    have w : u.regValue .rsi = s.regValue .r12 := by
      have w : u.regValue .rsi = _ :=
        (F4011a0P02.row401bea.step inv.endpoint.refined.machine active (bv_of pc) step).1.writes
      rw [w]; rfl
    have r12 := r12_key inv sf active (by omega) (by omega)
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [w, r12, regSpec_of_regsAt (pc := 0x401bea) (assigned := [.rsi]) (by decide +kernel)
      inv active pc step .rdx (by decide), f]
    decide)

theorem s_429 : StepOkS 0x403429 :=
  valS (n := 0x40342c) (cl' := .win) (move := by
    intro h s w i u es inv sf active step pc _ c
    have f : Cl.Fact (.dx 0x41) (ctxOf s) := source (by decide) c
    have w : u.regValue .rsi = s.regValue .r14 := by
      have w : u.regValue .rsi = _ :=
        (F4011a0P08.row403429.step inv.endpoint.refined.machine active (bv_of pc) step).1.writes
      rw [w]; rfl
    simp only [Cl.Fact, rv_ctxOf] at f ⊢
    rw [w, r14_at inv sf active pc, regSpec_of_regsAt (pc := 0x403429) (assigned := [.rsi])
      (by decide +kernel) inv active pc step .rdx (by decide), f]
    decide)

theorem s_3ea : StepOkS 0x4063ea :=
  win15S F4063b0.row4063ea F4063b0.row4063bb 0x4063ed tstr_closed rfl (by decide)
theorem s_55a : StepOkS 0x40655a :=
  win15S F406520.row40655a F406520.row40652b 0x40655d bstr_closed rfl (by decide)

/-- The sources of the walk. -/
def srcs : List Nat := [
  0x40193a, 0x40193f, 0x401942, 0x40194a, 0x401bdd, 0x401be2, 0x401bea, 0x401bed,
  0x401bf3, 0x401bf8, 0x401c00, 0x401c08, 0x401f1b, 0x401f23, 0x401f2b, 0x401f30,
  0x402667, 0x40266f, 0x402677, 0x40267c, 0x402d20, 0x402d28, 0x402d30, 0x402d35,
  0x403421, 0x403426, 0x403429, 0x40342c, 0x403437, 0x40343f, 0x403444, 0x40309a,
  0x402ded, 0x402df2, 0x402df9, 0x402e3b, 0x402e40, 0x402e47,
  0x402e54, 0x402e5b, 0x402e63, 0x402e68, 0x402e7d, 0x402e82, 0x402e89,
  0x402e9e, 0x402ea6, 0x402eab,
  0x4063b0, 0x4063b2, 0x4063b4, 0x4063b6, 0x4063b7, 0x4063b8, 0x4063ea, 0x4063ed, 0x4063f0,
  0x406520, 0x406522, 0x406524, 0x406526, 0x406527, 0x406528, 0x40655a, 0x40655d, 0x406560,
  0x4067f0, 0x4067f3, 0x4067f6, 0x4067f9, 0x4067fd, 0x406800, 0x406804, 0x406807, 0x406809,
  0x40680c, 0x40680f, 0x406813, 0x406816, 0x406819, 0x40681c]

theorem t_40193a : StepOkS 0x40193a := dxImmS F4011a0P01.row40193a 0x40193f 0x41
theorem t_40193f : StepOkS 0x40193f := keepS 0x40193f 0x401942
theorem t_401942 : StepOkS 0x401942 := winLeaS F4011a0P02.row401942 0x40194a 0x1e8 0x41
theorem t_40194a : StepOkS 0x40194a := keepS 0x40194a 0x4067f0
theorem t_401bdd : StepOkS 0x401bdd := dxImmS F4011a0P02.row401bdd 0x401be2 0x41
theorem t_401be2 : StepOkS 0x401be2 := keepS 0x401be2 0x401bea
theorem t_401bed : StepOkS 0x401bed := keepS 0x401bed 0x4067f0
theorem t_401bf3 : StepOkS 0x401bf3 := dxImmS F4011a0P02.row401bf3 0x401bf8 0x61
theorem t_401bf8 : StepOkS 0x401bf8 := keepS 0x401bf8 0x401c00
theorem t_401c00 : StepOkS 0x401c00 := winLeaS F4011a0P02.row401c00 0x401c08 0x1e0 0x61
theorem t_401c08 : StepOkS 0x401c08 := keepS 0x401c08 0x4067f0
theorem t_401f1b : StepOkS 0x401f1b := siLeaS F4011a0P03.row401f1b 0x401f23 0x1e8 0x447bb8
theorem t_401f23 : StepOkS 0x401f23 := keepS 0x401f23 0x401f2b
theorem t_401f2b : StepOkS 0x401f2b := winDxS F4011a0P03.row401f2b 0x401f30 0x447bb8 0x41
theorem t_401f30 : StepOkS 0x401f30 := keepS 0x401f30 0x4067f0
theorem t_402667 : StepOkS 0x402667 := siLeaS F4011a0P04.row402667 0x40266f 0x1e8 0x447bb8
theorem t_40266f : StepOkS 0x40266f := keepS 0x40266f 0x402677
theorem t_402677 : StepOkS 0x402677 := winDxS F4011a0P04.row402677 0x40267c 0x447bb8 0x41
theorem t_40267c : StepOkS 0x40267c := keepS 0x40267c 0x4067f0
theorem t_402d20 : StepOkS 0x402d20 := siLeaS F4011a0P06.row402d20 0x402d28 0x180 0x447b50
theorem t_402d28 : StepOkS 0x402d28 := keepS 0x402d28 0x402d30
theorem t_402d30 : StepOkS 0x402d30 := winDxS F4011a0P06.row402d30 0x402d35 0x447b50 0x41
theorem t_402d35 : StepOkS 0x402d35 := keepS 0x402d35 0x4067f0
theorem t_403421 : StepOkS 0x403421 := dxImmS F4011a0P08.row403421 0x403426 0x41
theorem t_403426 : StepOkS 0x403426 := keepS 0x403426 0x403429
theorem t_40342c : StepOkS 0x40342c := keepS 0x40342c 0x4067f0
theorem t_403437 : StepOkS 0x403437 := siLeaS F4011a0P08.row403437 0x40343f 0xf8 0x447ac8
theorem t_40343f : StepOkS 0x40343f := winDxS F4011a0P08.row40343f 0x403444 0x447ac8 0x41
theorem t_403444 : StepOkS 0x403444 := keepS 0x403444 0x4067f0
theorem t_402ded : StepOkS 0x402ded := dxImmS F4011a0P06.row402ded 0x402df2 9
theorem t_402df2 : StepOkS 0x402df2 := winSiS F4011a0P06.row402df2 0x402df9 9 0x40724f
theorem t_402df9 : StepOkS 0x402df9 := keepS 0x402df9 0x4063b0
theorem t_402e3b : StepOkS 0x402e3b := dxImmS F4011a0P07.row402e3b 0x402e40 5
theorem t_402e40 : StepOkS 0x402e40 := winSiS F4011a0P07.row402e40 0x402e47 5 0x407258
theorem t_402e47 : StepOkS 0x402e47 := keepS 0x402e47 0x4063b0
theorem t_402e5b : StepOkS 0x402e5b := keepS 0x402e5b 0x402e63
theorem t_402e63 : StepOkS 0x402e63 := winDxS F4011a0P07.row402e63 0x402e68 0x4510c0 0x20
theorem t_402e68 : StepOkS 0x402e68 := keepS 0x402e68 0x406520
theorem t_402e7d : StepOkS 0x402e7d := dxImmS F4011a0P07.row402e7d 0x402e82 0xa
theorem t_402e82 : StepOkS 0x402e82 := winSiS F4011a0P07.row402e82 0x402e89 0xa 0x40725d
theorem t_402e89 : StepOkS 0x402e89 := keepS 0x402e89 0x4063b0
theorem t_402e9e : StepOkS 0x402e9e := siLeaS F4011a0P07.row402e9e 0x402ea6 0xf8 0x447ac8
theorem t_402ea6 : StepOkS 0x402ea6 := winDxS F4011a0P07.row402ea6 0x402eab 0x447ac8 0x41
theorem t_402eab : StepOkS 0x402eab := keepS 0x402eab 0x406520
theorem t_4063b0 : StepOkS 0x4063b0 := keepS 0x4063b0 0x4063b2
theorem t_4063b2 : StepOkS 0x4063b2 := keepS 0x4063b2 0x4063b4
theorem t_4063b4 : StepOkS 0x4063b4 := keepS 0x4063b4 0x4063b6
theorem t_4063b6 : StepOkS 0x4063b6 := keepS 0x4063b6 0x4063b7
theorem t_4063b7 : StepOkS 0x4063b7 := keepS 0x4063b7 0x4063b8
theorem t_4063b8 : StepOkS 0x4063b8 := win14S F4063b0.row4063b8 0x4063bb
theorem t_4063ed : StepOkS 0x4063ed := winRdxS F4063b0.row4063ed 0x4063f0
theorem t_4063f0 : StepOkS 0x4063f0 := keepS 0x4063f0 0x4067f0
theorem t_406520 : StepOkS 0x406520 := keepS 0x406520 0x406522
theorem t_406522 : StepOkS 0x406522 := keepS 0x406522 0x406524
theorem t_406524 : StepOkS 0x406524 := keepS 0x406524 0x406526
theorem t_406526 : StepOkS 0x406526 := keepS 0x406526 0x406527
theorem t_406527 : StepOkS 0x406527 := keepS 0x406527 0x406528
theorem t_406528 : StepOkS 0x406528 := win14S F406520.row406528 0x40652b
theorem t_40655d : StepOkS 0x40655d := winRdxS F406520.row40655d 0x406560
theorem t_406560 : StepOkS 0x406560 := keepS 0x406560 0x4067f0

theorem allSteps (dec : DecodedSlice) : ∀ a ∈ srcs, StepOkS a := by
  simp only [srcs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨t_40193a, t_40193f, t_401942, t_40194a, t_401bdd, t_401be2, s_bea, t_401bed, t_401bf3,
    t_401bf8, t_401c00, t_401c08, t_401f1b, t_401f23, t_401f2b, t_401f30, t_402667, t_40266f,
    t_402677, t_40267c, t_402d20, t_402d28, t_402d30, t_402d35, t_403421, t_403426, s_429,
    t_40342c, t_403437, t_40343f, t_403444, s_09a dec, t_402ded, t_402df2, t_402df9, t_402e3b,
    t_402e40, t_402e47, s_e54, t_402e5b, t_402e63, t_402e68, t_402e7d, t_402e82, t_402e89,
    t_402e9e, t_402ea6, t_402eab, t_4063b0, t_4063b2, t_4063b4, t_4063b6, t_4063b7, t_4063b8,
    s_3ea, t_4063ed, t_4063f0, t_406520, t_406522, t_406524, t_406526, t_406527, t_406528, s_55a,
    t_40655d, t_406560, s_7f0, s_7f3, s_7f6, s_7f9, s_7fd, s_800, s_804, s_807, s_809, s_80c,
    s_80f, s_813, s_816, s_819, s_81c⟩

/-! ## The walk -/

theorem all_flatten_chunks {α : Type} {f : α → Bool} {l : List (List α)} (k : Nat)
    (a : (l.take k).flatten.all f = true) (b : (l.drop k).flatten.all f = true) :
    l.flatten.all f = true := by
  rw [← List.take_append_drop k l, List.flatten_append, List.all_append, a, b]
  rfl

/-! The sweep in four kernel checks of twenty census regions each. -/

set_option maxRecDepth 32768 in
theorem sweep0 : (All.allRegions.take 20).flatten.all (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
theorem sweep1 : ((All.allRegions.drop 20).take 20).flatten.all
    (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
theorem sweep2 : (((All.allRegions.drop 20).drop 20).take 20).flatten.all
    (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
theorem sweep3 : (((All.allRegions.drop 20).drop 20).drop 20).flatten.all
    (Pid1Entries.intoOk srcs zone) = true := by
  decide +kernel

theorem sweep : All.allEntries.all (Pid1Entries.intoOk srcs zone) = true :=
  all_flatten_chunks 20 sweep0 (all_flatten_chunks 20 sweep1 (all_flatten_chunks 20 sweep2 sweep3))

set_option maxRecDepth 32768 in
theorem calls : All.allEntries.all (Pid1Entries.callOk zone) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem zone_ok : zone.all (fun n => ReleasePC.reached n &&
    ReleasePC.cryptoCalls.all fun row => row.2.2 != n) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sys_ok : (Coverage.syscallRows.map Prod.fst).all (fun n =>
    decide (n + 2 < 2 ^ 64) && (table.lookup (n + 2)).isNone) = true := by decide +kernel

theorem bounds : ∀ n ∈ zone, ReleasePC.reached n = true ∧
    ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
  intro n mem
  have ok := List.all_eq_true.mp zone_ok n mem
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ok
  exact ⟨ok.1, ok.2⟩

theorem clause_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : Clause (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp sys_ok _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [Census.syscallComplete_rip, rip, Pid1Entries.Tail.toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem src_boot {b s} (loaded : sBoot installed gateElf b = some s) : SrcInv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  unfold Clause
  rw [at_]
  trivial

/-- One selected PID-1 step keeps the clause at the successor. -/
theorem clause_step (dec : DecodedSlice) {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (selU : Control.selected u) (held : SrcInv s)
    (before : ∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before) :
    Clause u.RIP.toNat (ctxOf u) := by
  cases look : table.lookup u.RIP.toNat with
  | none =>
    unfold Clause
    rw [look]
    trivial
  | some cl =>
    have target : u.RIP.toNat ∈ zone := zone_eq ▸ List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
    rcases Pid1Entries.Wipe.into_cryptoS srcs zone sweep calls bounds inv sf active step selU
        target with src | ⟨f, tail, head, call, landed⟩
    · exact allSteps dec _ src inv sf active step rfl before
        (held (ctxOf s) (Control.activeContext active.1 active.2))
    · exfalso
      rcases Pid1Entries.readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self)
          call with ⟨_, cont⟩ | ⟨_, cont⟩ <;>
        (rw [landed, cont] at target; exact absurd target (by decide))

/-- `SrcInv` at every reachable state, and at the source of every earlier edge. -/
theorem src_inv (dec : DecodedSlice) {h s w} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) :
    SrcInv s ∧ ∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before := by
  refine (fun all => ⟨all.1 sf, fun split => (all.2 split).1 (src_prefix sf split)⟩)
    (History.historyOfInvariant (A := fun h s => SourceFacts h s → SrcInv s)
      (fun _ loaded _ => src_boot loaded) ?_ inv)
  intro h e held past w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS : SrcInv e.before := held sfS
  have before : ∀ {pre x tail}, h = pre ++ x :: tail → SrcInv x.before :=
    fun split => (past split).1 (src_prefix sfS split)
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases Census.pid1_run_row_or_syscall source active step with
      row | ⟨task, entry, found, phase, _⟩
    · have selU := Pid1Entries.selected_of_row row active
      cases Pid1Entries.visible_selected selU vis
      exact clause_step dec source sfS active step selU heldS before
    · rw [Pid1Entries.hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact clause_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

/-- The clause at the successor of an ordinary run. -/
theorem RunAfter.clause (dec : DecodedSlice) {h s w i u} (r : RunAfter h s w i u) :
    Clause u.RIP.toNat (ctxOf u) := by
  obtain ⟨held, before⟩ := src_inv dec r.inv r.src
  exact clause_step dec r.inv r.src r.on r.step r.after held before

end MemcpySrc

/-! ## The three `rep movs` guards -/

section Movs
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift X86.UserProcess Census
  CallSetup

/-- One step of `rep movs` of `n` bits (`len` bytes): RCX zero, or DF clear, RSI readable and RDI
writable. -/
theorem repMovs_guard {n L len : Nat} (hn : n / 8 = len) {p : BitVec 64} {st : KernelState}
    (hrip : st.RIP = p)
    (ok : rcx.read st ≠ 0 → (X86Proofs.Lift.Reg.df.read st).get 1 = 0 ∧
      Readable st.external (rsi.read st) len ∧ Writable Img.code st.external (rdi.read st) len) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepMovsStepPre p len)) (repMovsStepEffect n p L) st
      st.external := by
  by_cases hz : rcx.read st = 0
  · have he : repMovsStepEffect n p L st =
        { rip := p + BitVec.ofNat 64 L,
          writes := [⟨rsi, rsi.read st⟩, ⟨rdi, rdi.read st⟩, ⟨rcx, rcx.read st⟩] } := by
      simp only [repMovsStepEffect, hz, ↓reduceIte]
    have hmem : ∀ c ∈ (repMovsStepEffect n p L st).components, c.isMem = false := by
      rw [he]; simp [Effect.components, Component.isMem, rsi, rdi, rcx]
    exact ⟨(forAllInputs_repMovsStepPre hrip).2 (.inl hz), writesOk_noMem hmem⟩
  · obtain ⟨df, R, W⟩ := ok hz
    have he : repMovsStepEffect n p L st = repMovsIterEffect n p L st := by
      simp only [repMovsStepEffect, hz, ↓reduceIte]
    have hc : (repMovsStepEffect n p L st).components.filter Component.isMem =
        [.mem (rdi.read st) len] := by
      rw [he, repMovsIterEffect_components, ← hn]; rfl
    exact ⟨(forAllInputs_repMovsStepPre hrip).2 (.inr ⟨df, R, W.1, W.2.1⟩),
      (writesOk_store_iff hc).2 W.2.2⟩

/-- The site at `pc` is a REP store of `len`-byte elements whose objects lie in the gate BSS (as
`stosSite` of the REP module). -/
def movsSite (len pc : Nat) : Bool :=
  match Census.Prov.pointerStoreAt pc with
  | some site => decide (site.kind = .rep len) &&
      site.alternatives.all (fun alt => objWithin 0x408000 0x554728 alt.object)
  | none => false

theorem movsSite_spec {len pc : Nat} (ok : movsSite len pc = true) :
    ∃ site, Census.Prov.pointerStoreAt pc = some site ∧ site.kind = .rep len ∧
      site.alternatives.all (fun alt => objWithin 0x408000 0x554728 alt.object) = true := by
  unfold movsSite at ok
  split at ok
  next site found =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨site, found, ok.1, ok.2⟩
  next => contradiction

/-- The REP window `[RDI, RDI + len)` inside `[lo, hi)`. -/
theorem movs_window {s : KernelState} {len lo hi : Nat} (hlen : 0 < len) (hlo : len ≤ lo)
    (may : ∀ byte, (WriteCensus.WriteKind.rep len).MayWrite s byte → lo ≤ byte ∧ byte < hi)
    (nz : s.regValue .rcx ≠ 0) :
    lo ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + len ≤ hi :=
  window_of_bytes hlen hlo fun j hj => may _
    (⟨nz, j, hj, rfl⟩ : s.regValue .rcx ≠ 0 ∧ ∃ j' < len,
      (s.regValue .rdi + BitVec.ofNat 64 j).toNat = (s.regValue .rdi + BitVec.ofNat 64 j').toNat)

private def rodataSeg : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem rodataSeg_mem : rodataSeg ∈ Qemu.image.loads :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- PID 1's read-only data pages give the lift's data-read permission (as
`IndirectDispatch.rodata_readable`). -/
private theorem rodata_readable {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (a : BitVec 64) (n : Nat) (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable s.external a n := by
  refine ⟨by change a.toNat + n ≤ 2^47; omega, ?_⟩
  intro j lt
  have bound : a.toNat + j - 0x407000 < rodataSeg.memsz := by change _ < 0x318; omega
  obtain ⟨space, m, bp, vm, page, backing, perm, _⟩ := images.segment rodataSeg_mem bound
  have active : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, current,
      found, images.taskSpace t found, vm]
  have addr : rodataSeg.vaddr + (a.toNat + j - 0x407000) = a.toNat + j := by
    change 0x407000 + _ = _; omega
  refine ⟨m, by simpa only [active, addr] using page, ?_⟩
  change m.pagePermissions.allows .read = true
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, backing, kind, state, perm, rodataSeg,
      AddressSpace.Permissions.allows, Loader.LoadSegment.permissions, Loader.PF_R, Loader.PF_W,
      Loader.PF_X]

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

private theorem task (r : RunAfter h s w i u) : ∃ t, u.external.task? pid1 = some t := by
  cases e : u.external.task? pid1 with
  | none =>
    have live := r.after.2
    rw [e] at live
    exact (Bool.noConfusion live)
  | some t => exact ⟨_, rfl⟩

/-- The read-only data segment at every framed attempt state of the successor. -/
private theorem rodataRead (r : RunAfter h s w i u) {t : KernelState}
    (frame : Control.GuardFrame t u) (j : StepInputs) {a : BitVec 64} {n : Nat}
    (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable (attemptState t j.bits).external a n := by
  obtain ⟨layout, _⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨task, found⟩ := r.task
  exact (frame.readable a n).2 (rodata_readable layout r.after.1 task found a n lo hi)

/-- A window of `MemcpySrc.InWin` is readable at every framed attempt state of the successor. -/
theorem winRead (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (j : StepInputs) {a : BitVec 64} {n : Nat} (win : MemcpySrc.InWin a.toNat n) :
    Readable (attemptState t j.bits).external a n := by
  rcases win with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact r.rodataRead frame j lo hi
  · exact (r.facts frame j).read a n lo hi

/-- DF is clear at every framed attempt state of the successor (as `RunAfter.direction` of the
REP module). -/
theorem dfClear (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (k : StepInputs) : (X86Proofs.Lift.Reg.df.read (attemptState t k.bits)).get 1 = 0 := by
  have df : u.RFLAGS.DF = 0 := r.target.pid1Ctx.df r.after
  have flags : t.RFLAGS = u.RFLAGS := congrArg (·.RFLAGS) frame.context
  rw [← dfBit_eq_get]
  change dfBit t.RFLAGS = 0
  rw [flags]
  exact df

end RunAfter

/-- The REP MOVS at `p`: the destination in the gate BSS by the census store objects, the source
by `src`. -/
private theorem movsAt {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {n L len : Nat}
    (hn : n / 8 = len) (site : movsSite len p.toNat = true) (hlen : 0 < len)
    (hlo : len ≤ 0x408000)
    (src : u.regValue .rcx ≠ 0 → MemcpySrc.InWin (u.regValue .rsi).toNat len) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepMovsStepPre p len)) (repMovsStepEffect n p L)
      (attemptState t k.bits) (attemptState t k.bits).external := by
  obtain ⟨site, found, kind, inside⟩ := movsSite_spec site
  apply repMovs_guard (st := attemptState t k.bits) hn (frame.rip.trans rip)
  intro nz
  have rcxEq : t.regValue .rcx = u.regValue .rcx := frame.regValue .rcx
  have rdiEq : t.regValue .rdi = u.regValue .rdi := frame.regValue .rdi
  have rsiEq : t.regValue .rsi = u.regValue .rsi := frame.regValue .rsi
  change t.regValue .rcx ≠ 0 at nz
  rw [rcxEq] at nz
  obtain ⟨alt, mem, cov, _⟩ := Census.Prov.pointerStore_of_table r.table
    (show Census.Prov.pointerStoreAt u.RIP.toNat = some site by rw [rip]; exact found)
  have may := covers_within cov (List.all_eq_true.mp inside alt mem)
  rw [kind, LinuxUserProofs.VM.install_capture] at may
  obtain ⟨lo', hi'⟩ := movs_window hlen hlo may nz
  refine ⟨r.dfClear frame k, ?_, ?_⟩
  · change Readable (attemptState t k.bits).external (t.regValue .rsi) len
    rw [rsiEq]
    exact r.winRead frame k (src nz)
  · change Writable Img.code (attemptState t k.bits).external (t.regValue .rdi) len
    rw [rdiEq]
    exact (r.facts frame k).write _ _ lo' hi'

/-- The clause of `MemcpySrc.table` at the successor's PC. -/
theorem clauseAt (dec : MemcpySrc.DecodedSlice) {h s w i u} (r : RunAfter h s w i u)
    {p : BitVec 64} (rip : u.RIP = p) {cl : MemcpySrc.Cl}
    (look : MemcpySrc.table.lookup p.toNat = some cl) : cl.Fact (MemcpySrc.ctxOf u) := by
  have c := MemcpySrc.RunAfter.clause dec r
  rw [rip] at c
  exact MemcpySrc.source look c

theorem pos_of_ne {x : BitVec 64} (nz : x ≠ 0) : 0 < x.toNat := by
  rcases Nat.eq_zero_or_pos x.toNat with e | e
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) nz
  · exact e

private theorem loc_406807 : Control.locate 0x406807 = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 1, 7, Img.Fn.f_4067f0.b1 Img.place_f_4067f0⟩ := by
  kernel_rfl
private theorem loc_406813 : Control.locate 0x406813 = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 3, 11, Img.Fn.f_4067f0.b3 Img.place_f_4067f0⟩ := by
  kernel_rfl
private theorem loc_40681c : Control.locate 0x40681c = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 5, 14, Img.Fn.f_4067f0.b5 Img.place_f_4067f0⟩ := by
  kernel_rfl

/-- memcpy's unaligned head `rep movsb`: the source from the memcpy walk (`MemcpySrc`). -/
theorem memcpyGuard_406807 (dec : MemcpySrc.DecodedSlice) : ResidueGuard 0x406807 :=
  residue_at (p := 0x406807) rfl loc_406807 fun r rip t frame k => by
    residue_block Img.Fn.f_4067f0.b1
    refine movsAt r rip frame k rfl (by decide +kernel) (by decide) (by decide) fun nz => ?_
    have f := clauseAt dec r rip (cl := .lead) (by decide)
    simp only [MemcpySrc.Cl.Fact, MemcpySrc.rv_ctxOf] at f
    have pos := pos_of_ne nz
    exact f.2.mono (by omega)

/-- memcpy's quadword middle `rep movsq`. -/
theorem memcpyGuard_406813 (dec : MemcpySrc.DecodedSlice) : ResidueGuard 0x406813 :=
  residue_at (p := 0x406813) rfl loc_406813 fun r rip t frame k => by
    residue_block Img.Fn.f_4067f0.b3
    refine movsAt r rip frame k rfl (by decide +kernel) (by decide) (by decide) fun nz => ?_
    have f := clauseAt dec r rip (cl := .words) (by decide)
    simp only [MemcpySrc.Cl.Fact, MemcpySrc.rv_ctxOf] at f
    have pos := pos_of_ne nz
    exact f.mono (by omega)

/-- memcpy's byte tail `rep movsb`. -/
theorem memcpyGuard_40681c (dec : MemcpySrc.DecodedSlice) : ResidueGuard 0x40681c :=
  residue_at (p := 0x40681c) rfl loc_40681c fun r rip t frame k => by
    residue_block Img.Fn.f_4067f0.b5
    refine movsAt r rip frame k rfl (by decide +kernel) (by decide) (by decide) fun nz => ?_
    have f := clauseAt dec r rip (cl := .tail) (by decide)
    simp only [MemcpySrc.Cl.Fact, MemcpySrc.rv_ctxOf] at f
    have pos := pos_of_ne nz
    exact f.mono (by omega)

end Movs
end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
