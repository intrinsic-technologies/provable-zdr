import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrBase
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DecSolo

/-! # `Dec::tstr` prologue: entry to the CALL of `head`

From the entry `A` (`RIP = 0x406060`, `rsp = 0x4479c8`): `push rbp; push r14; push rbx;
sub rsp,0x20; mov r14,rsi; mov rbx,rdi; lea rdi,[rsp+8]`, up to the CALL at `0x406073`. There
`rsp = 0x447990`, `rbx` is `A`'s `rdi`, `r14` and `rsi` are `A`'s `rsi`, `rdi = 0x447998`, the
saved `rbp r14 rbx` are the words at `0x4479c0 0x4479b8 0x4479b0`, and every other byte is `A`'s. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census
open X86 X86Proofs X86.UserProcess X86.Helpers AttestEnc

/-- Kept through the prologue: `rbp r12 r13 r15 rsi`, and the bytes outside the push slots. -/
def ProKeep (A : KernelState) (σ : Snap) : Prop :=
  σ.reg .rbp = A.regValue .rbp ∧ σ.reg .r12 = A.regValue .r12 ∧ σ.reg .r13 = A.regValue .r13 ∧
    σ.reg .r15 = A.regValue .r15 ∧ σ.reg .rsi = A.regValue .rsi ∧
    ∀ z, (z < 0x4479b0 ∨ 0x4479c8 ≤ z) → σ.mem z = Control.gateByte A z

/-- The three push slots. -/
def ProSlots (A : KernelState) (σ : Snap) : Prop :=
  AW σ.mem 0x4479c0 (A.regValue .rbp) ∧ AW σ.mem 0x4479b8 (A.regValue .r14) ∧
    AW σ.mem 0x4479b0 (A.regValue .rbx)

inductive Pro
  | e0 | e1 | e3 | e4 | e8 | eb | ee | call

def Pro.holds (A : KernelState) : Pro → Snap → Prop
  | .e0, σ => σ.rip = 0x406060 ∧ σ.reg .rsp = 0x4479c8 ∧ σ.reg .rbx = A.regValue .rbx ∧
      σ.reg .r14 = A.regValue .r14 ∧ σ.reg .rdi = A.regValue .rdi ∧ ProKeep A σ
  | .e1, σ => σ.rip = 0x406061 ∧ σ.reg .rsp = 0x4479c0 ∧ σ.reg .rbx = A.regValue .rbx ∧
      σ.reg .r14 = A.regValue .r14 ∧ σ.reg .rdi = A.regValue .rdi ∧ ProKeep A σ ∧
      AW σ.mem 0x4479c0 (A.regValue .rbp)
  | .e3, σ => σ.rip = 0x406063 ∧ σ.reg .rsp = 0x4479b8 ∧ σ.reg .rbx = A.regValue .rbx ∧
      σ.reg .rdi = A.regValue .rdi ∧ ProKeep A σ ∧
      AW σ.mem 0x4479c0 (A.regValue .rbp) ∧ AW σ.mem 0x4479b8 (A.regValue .r14)
  | .e4, σ => σ.rip = 0x406064 ∧ σ.reg .rsp = 0x4479b0 ∧ σ.reg .rdi = A.regValue .rdi ∧
      ProKeep A σ ∧ ProSlots A σ
  | .e8, σ => σ.rip = 0x406068 ∧ σ.reg .rsp = 0x447990 ∧ σ.reg .rdi = A.regValue .rdi ∧
      ProKeep A σ ∧ ProSlots A σ
  | .eb, σ => σ.rip = 0x40606b ∧ σ.reg .rsp = 0x447990 ∧ σ.reg .rdi = A.regValue .rdi ∧
      σ.reg .r14 = A.regValue .rsi ∧ ProKeep A σ ∧ ProSlots A σ
  | .ee, σ => σ.rip = 0x40606e ∧ σ.reg .rsp = 0x447990 ∧ σ.reg .rbx = A.regValue .rdi ∧
      σ.reg .r14 = A.regValue .rsi ∧ ProKeep A σ ∧ ProSlots A σ
  | .call, σ => σ.rip = 0x406073 ∧ σ.reg .rsp = 0x447990 ∧ σ.reg .rbx = A.regValue .rdi ∧
      σ.reg .r14 = A.regValue .rsi ∧ σ.reg .rdi = 0x447998 ∧ ProKeep A σ ∧ ProSlots A σ

/-- `ProKeep` across a step that keeps `rbp r12 r13 r15 rsi` and the bytes outside the slots. -/
theorem ProKeep.step {A x y : KernelState}
    (r5 : y.regValue .rbp = x.regValue .rbp) (r12 : y.regValue .r12 = x.regValue .r12)
    (r13 : y.regValue .r13 = x.regValue .r13) (r15 : y.regValue .r15 = x.regValue .r15)
    (r6 : y.regValue .rsi = x.regValue .rsi)
    (mem : ∀ z, (z < 0x4479b0 ∨ 0x4479c8 ≤ z) → Control.gateByte y z = Control.gateByte x z)
    (k : ProKeep A (snap x)) : ProKeep A (snap y) :=
  ⟨r5.trans k.1, r12.trans k.2.1, r13.trans k.2.2.1, r15.trans k.2.2.2.1, r6.trans k.2.2.2.2.1,
    fun z hz => (mem z hz).trans (k.2.2.2.2.2 z hz)⟩

theorem ProSlots.quiet {A x y : KernelState}
    (mem : ∀ z, Control.gateByte y z = Control.gateByte x z) (k : ProSlots A (snap x)) :
    ProSlots A (snap y) :=
  ⟨AW.mono (fun z _ _ => mem z) k.1, AW.mono (fun z _ _ => mem z) k.2.1,
    AW.mono (fun z _ _ => mem z) k.2.2⟩

/-- A PID-1 instruction at a prologue position before the CALL. -/
theorem pro_step {A : KernelState} {h x w y i es v} (invX : Invariant installed h x w)
    (invY : Invariant installed (h ++ [⟨x, .run i, y, es⟩]) y v) (on : Control.selected x)
    (p : Pro) (hp : p.holds A (snap x)) (ns : x.RIP ∉ ([0x406073] : List (BitVec 64)))
    (step : Engine.step P x (.run i) = .next y es) :
    KernelTables x y ∧ ∃ p : Pro, p.holds A (snap y) := by
  have m := invX.endpoint.refined.machine
  have my := invY.endpoint.refined.machine
  cases p with
  | e0 =>
    obtain ⟨pc, sp, bx, r14, di, kp⟩ := hp
    obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406060.row406060 m on pc step
    have selY := selected_of_tables tbl on
    have w1 : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1
    have w2 : memLoad y.external (x.regValue .rsp - 8) 64 = x.regValue .rbp := eff.writes.2
    simp only [snap_reg] at sp
    rw [sp] at w1 w2
    have fr (z) (hz : z < 0x4479c0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
      refine kept z ?_; intro w hw
      change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
      rw [sp] at hw
      have hin := writeBytes_mem64_in (n := 0x4479c0) (by decide) (by decide) w hw; omega
    refine ⟨tbl, .e1, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, w1, ?_, ?_, ?_, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z hz => fr z (by omega)) kp, ?_⟩
    · exact (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx
    · exact (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14
    · exact (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
    · have hw := AttestWord.of_memLoad my selY w2 (by decide) (by decide)
      rw [show x.regValue .rbp = A.regValue .rbp from kp.1,
        show (0x4479c8 - 8 : BitVec 64).toNat = 0x4479c0 from by decide] at hw
      exact hw
  | e1 =>
    obtain ⟨pc, sp, bx, r14, di, kp, s1⟩ := hp
    obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406060.row406061 m on pc step
    have selY := selected_of_tables tbl on
    have w1 : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1
    have w2 : memLoad y.external (x.regValue .rsp - 8) 64 = x.regValue .r14 := eff.writes.2
    simp only [snap_reg] at sp
    rw [sp] at w1 w2
    have fr (z) (hz : z < 0x4479b8 ∨ 0x4479c0 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
      refine kept z ?_; intro w hw
      change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
      rw [sp] at hw
      have hin := writeBytes_mem64_in (n := 0x4479b8) (by decide) (by decide) w hw; omega
    refine ⟨tbl, .e3, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, w1, ?_, ?_, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z hz => fr z (by omega)) kp,
      AW.mono (fun z _ _ => fr z (by omega)) s1, ?_⟩
    · exact (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx
    · exact (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
    · have hw := AttestWord.of_memLoad my selY w2 (by decide) (by decide)
      simp only [snap_reg] at r14
      rw [r14, show (0x4479c0 - 8 : BitVec 64).toNat = 0x4479b8 from by decide] at hw
      exact hw
  | e3 =>
    obtain ⟨pc, sp, bx, di, kp, s1, s2⟩ := hp
    obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406060.row406063 m on pc step
    have selY := selected_of_tables tbl on
    have w1 : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1
    have w2 : memLoad y.external (x.regValue .rsp - 8) 64 = x.regValue .rbx := eff.writes.2
    simp only [snap_reg] at sp
    rw [sp] at w1 w2
    have fr (z) (hz : z < 0x4479b0 ∨ 0x4479b8 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
      refine kept z ?_; intro w hw
      change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
      rw [sp] at hw
      have hin := writeBytes_mem64_in (n := 0x4479b0) (by decide) (by decide) w hw; omega
    refine ⟨tbl, .e4, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, w1, ?_, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z hz => fr z (by omega)) kp,
      AW.mono (fun z _ _ => fr z (by omega)) s1, AW.mono (fun z _ _ => fr z (by omega)) s2, ?_⟩
    · exact (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
    · have hw := AttestWord.of_memLoad my selY w2 (by decide) (by decide)
      simp only [snap_reg] at bx
      rw [bx, show (0x4479b8 - 8 : BitVec 64).toNat = 0x4479b0 from by decide] at hw
      exact hw
  | e4 =>
    obtain ⟨pc, sp, di, kp, sl⟩ := hp
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406060.row406064 m on pc step rfl
    have w1 : y.regValue .rsp = x.regValue .rsp - 0x20 := eff.writes
    simp only [snap_reg] at sp
    rw [sp] at w1
    refine ⟨tbl, .e8, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, w1, ?_, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z _ => same z) kp, ProSlots.quiet same sl⟩
    · exact (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  | e8 =>
    obtain ⟨pc, sp, di, kp, sl⟩ := hp
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406060.row406068 m on pc step rfl
    have w1 : y.regValue .r14 = x.regValue .rsi := eff.writes
    refine ⟨tbl, .eb, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, ?_, ?_, w1.trans kp.2.2.2.2.1, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z _ => same z) kp,
      ProSlots.quiet same sl⟩
    · exact (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp
    · exact (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  | eb =>
    obtain ⟨pc, sp, di, r14, kp, sl⟩ := hp
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406060.row40606b m on pc step rfl
    have w1 : y.regValue .rbx = x.regValue .rdi := eff.writes
    refine ⟨tbl, .ee, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, ?_, w1.trans di, ?_, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z _ => same z) kp,
      ProSlots.quiet same sl⟩
    · exact (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp
    · exact (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  | ee =>
    obtain ⟨pc, sp, bx, r14, kp, sl⟩ := hp
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406060.row40606e m on pc step rfl
    have w1 : y.regValue .rdi = x.regValue .rsp + 8 := eff.writes
    simp only [snap_reg] at sp
    rw [sp] at w1
    refine ⟨tbl, .call, ?_⟩
    simp only [Pro.holds]
    refine ⟨eff.rip, ?_, ?_, ?_, w1, ProKeep.step ?_ ?_ ?_ ?_ ?_ (fun z _ => same z) kp,
      ProSlots.quiet same sl⟩
    · exact (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp
    · exact (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx
    · exact (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14
    · exact eff.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
    · exact eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  | call =>
    exact (ns (by simp only [Pro.holds, snap_rip] at hp; simp [hp.1])).elim

theorem pro_rip {A : KernelState} {σ : Snap} {p : Pro} (hp : p.holds A σ) :
    σ.rip ∈ ([0x406060, 0x406061, 0x406063, 0x406064, 0x406068, 0x40606b, 0x40606e, 0x406073] :
      List (BitVec 64)) := by
  cases p <;> simp only [Pro.holds] at hp <;> simp [hp.1]

/-- **The prologue.** -/
theorem tstr_prologue {A steps t h w} (path : DispatcherPath A steps t)
    (inv : Invariant installed (h ++ steps) t w) (solo : Solo pid1 A)
    (rip : A.RIP = 0x406060) (sp : A.regValue .rsp = 0x4479c8)
    (tOut : t.RIP ∉ ([0x406060, 0x406061, 0x406063, 0x406064, 0x406068, 0x40606b, 0x40606e,
      0x406073] : List (BitVec 64))) :
    ∃ front z back i, steps = front ++ z :: back ∧ z.decision = .run i ∧
      Pro.holds A .call (snap z.before) ∧ Solo pid1 z.before ∧
      (∀ y ∈ front, stackChange y = .keep) ∧ (∀ y ∈ front, Solo pid1 y.before) ∧
      DispatcherPath A front z.before ∧
      Engine.step P z.before (.run i) = .next z.after z.events ∧ DispatcherPath z.after back t := by
  have keep0 : ProKeep A (snap A) := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have start : Pro.holds A .e0 (snap A) := by
    simp only [Pro.holds]
    exact ⟨rip, sp, rfl, rfl, rfl, keep0⟩
  have soloOf : ∀ {h y w}, Invariant installed h y w → Control.selected y →
      (∃ p : Pro, p.holds A (snap y)) → Solo pid1 y := by
    intro h y w invY selY ⟨p, hp⟩
    refine dec_solo invY selY ?_
    have r := pro_rip hp
    simp only [snap_rip, List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with r | r | r | r | r | r | r | r <;> rw [r] <;> decide
  rcases walk_run (stops := [0x406073]) (fun x => ∃ p : Pro, p.holds A (snap x))
      (fun v ⟨p, hp⟩ => ⟨p, (snap_of_view v) ▸ hp⟩) soloOf
      (fun invX invY on ⟨p, hp⟩ ns step => by
        obtain ⟨tbl, py⟩ := pro_step invX invY on p hp ns step
        exact ⟨selected_of_tables tbl on, py⟩)
      path inv solo ⟨.e0, start⟩ with
    ⟨⟨p, hp⟩, _, _⟩ | ⟨front, z, back, i, eq, dz, stop, ⟨p, hp⟩, sz, pf, pa, st, pb⟩
  · exact (tOut (pro_rip hp)).elim
  · have hc : p = .call := by
      simp only [List.mem_singleton] at stop
      cases p <;> simp only [Pro.holds, snap_rip] at hp <;> first | rfl | exact absurd (hp.1.symm.trans stop) (by decide)
    subst hc
    refine ⟨front, z, back, i, eq, dz, hp, sz, ?_, fun y m => (pf y m).2.1, pa, st, pb⟩
    refine front_keeps (Pst := fun x => ∃ p : Pro, p.holds A (snap x)) (stops := [0x406073])
      (fun y m => ⟨(pf y m).1, (pf y m).2.2⟩) (fun x hx ns => ?_)
    obtain ⟨q, hq⟩ := hx
    have r := pro_rip hq
    simp only [snap_rip] at r
    simp only [List.mem_singleton] at ns
    simp only [List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with r | r | r | r | r | r | r | r <;> rw [r] <;> first | exact (ns r).elim | decide +kernel

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
