import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P07

/-! # The zero loop of `gate_phase`

After the attest call `0x40309a`, `gate_phase` zeroes `0x3000` bytes from the session `rbx`:
`mov $7,%eax` (`0x4030a0`), then per pass the eight byte stores `[rbx + rax - 7 .. rbx + rax]`
(`0x4030a5 .. 0x4030c8`), `add $8,%rax`, `cmp $0x3007,%rax`, `jne 0x4030a5`. So at every store
`rax % 8 = 7` and `rax ≤ 0x2fff` (the walk `zeroTable`), and `rbx = 0x44e040`
(`Session.Src.rbx_at`, span `0x402bdf .. 0x4030d6`): every store lies in
`[0x44e040, 0x451040)` (`zero_withinS`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Taken intoOk)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep sub_eq_zero_iff taken5)

/-- A `.regIdx b idx 0 k width` store whose address `b + idx + k` lies in `[lo, hi - width]`. -/
theorem within_regIdx0_of {F : List Edge → KernelState → Prop} {pc : BitVec 64} {b idx : Fin 16} {k : BitVec 64} {width lo hi : Nat}
    (spec : WriteSpec pc (.regIdx b idx 0 k width))
    (bound : ∀ {h s w}, Invariant installed h s w → F h s → Control.selected s → s.RIP = pc →
      lo ≤ (gpr64 s b + gpr64 s idx + k).toNat ∧ (gpr64 s b + gpr64 s idx + k).toNat + width ≤ hi)
    (small : hi ≤ 2 ^ 64) : StoreWithinOf F pc.toNat lo hi := by
  intro h s w i u es inv facts active at_ step a out
  have pcEq : s.RIP = pc := BitVec.eq_of_toNat_eq at_
  obtain ⟨blo, bhi⟩ := bound inv facts active pcEq
  refine (spec inv active pcEq step).1 a ?_
  rintro ⟨j, jlt, eq⟩
  rw [BitVec.shiftLeft_zero] at eq
  have addr : (gpr64 s b + gpr64 s idx + k + BitVec.ofNat 64 j).toNat =
      (gpr64 s b + gpr64 s idx + k).toNat + j := by
    rw [BitVec.toNat_add (gpr64 s b + gpr64 s idx + k), BitVec.toNat_ofNat]
    omega
  rw [addr] at eq
  omega

namespace Zero

inductive ZS
  | z | zAdded
  deriving DecidableEq

/-- `a = rax`. -/
def ZG : ZS → Vals → Prop
  | .z, v => v .rax % 8 = 7 ∧ v .rax ≤ 0x2fff
  | .zAdded, v => v .rax % 8 = 7 ∧ v .rax ≤ 0x3007

theorem keepMove (sh : ZS) (d : X86.Syntax.Reg) (out : d ≠ .rax := by decide) :
    ∀ v v' : Vals, (∀ r, r ≠ d → v' r = v r) → ZG sh v → ZG sh v' := by
  intro v v' e g
  have ea := e .rax (Ne.symm out)
  cases sh <;> simp only [ZG, ea] at g ⊢ <;> exact g

def zeroTable : Table ZS := [
  (0x4030a5, .reg .z), (0x4030aa, .reg .z), (0x4030af, .reg .z), (0x4030b4, .reg .z),
  (0x4030b9, .reg .z), (0x4030be, .reg .z), (0x4030c3, .reg .z), (0x4030c8, .reg .z),
  (0x4030cc, .reg .z), (0x4030d0, .reg .zAdded), (0x4030d6, .jcc 5 (some .z) none)]

def zeroSrc : List Nat :=
  [0x4030a0, 0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8,
   0x4030cc, 0x4030d0, 0x4030d6]

theorem s_0a0 : StepOk ZG zeroTable 0x4030a0 := by
  intro h s w i u es inv _ active step pc _
  have eff := fEff F4011a0P07.row4030a0 inv active step pc
  have rax : (ctxOf u).get .rax = (0x7 : BitVec 32).setWidth 64 := eff.writes
  refine land (next := 0x4030a5) (.reg .z) eff.rip (by decide) ?_
  show rv (ctxOf u) .rax % 8 = 7 ∧ rv (ctxOf u) .rax ≤ 0x2fff
  have v : rv (ctxOf u) .rax = 7 := by unfold rv; rw [rax]; rfl
  rw [v]
  decide

theorem s_0cc : StepOk ZG zeroTable 0x4030cc :=
  regStep zeroTable 0x4030cc 0x4030d0 .z .zAdded .rax
    (fun v => (v .rax + 8) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P07.row4030cc inv active step pc
      have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + (0x8 : BitVec 8).signExtend 64 :=
        eff.writes
      refine ⟨eff.rip, kept_of_effect eff rfl, fun _ => ?_⟩
      show ((ctxOf u).get .rax).toNat = (((ctxOf s).get .rax).toNat + 8) % 0x10000000000000000
      rw [rax, BitVec.toNat_add]
      rfl)
    (fun v v' _ d g => by
      simp only [ZG] at g ⊢
      rw [d]
      omega)

theorem s_0d0 : StepOk ZG zeroTable 0x4030d0 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P07.row4030d0 inv active step pc
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (0x3007 : BitVec 32).signExtend 64 == 0) := eff.flags.2.2.2.1
  have fact : ZG .zAdded (vals (ctxOf s)) := sourceReg (tbl := zeroTable) (by decide) c
  simp only [ZG, vals] at fact
  refine land (next := 0x4030d6) (.jcc 5 (some .z) none) eff.rip (by decide)
    ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have imm : ((0x3007 : BitVec 32).signExtend 64).toNat = 0x3007 := by decide +kernel
  have ne : rv (ctxOf s) .rax ≠ 0x3007 := fun eq =>
    z (BitVec.eq_of_toNat_eq (eq.trans imm.symm))
  show rv (ctxOf u) .rax % 8 = 7 ∧ rv (ctxOf u) .rax ≤ 0x2fff
  rw [rv_keep k .rax (by decide)]
  omega

/-- A store or other step that writes no register. -/
theorem keepRow (row : FastEffectSite) (a : Nat) (next : BitVec 64) (sh : ZS)
    (rowpc : row.pc.toNat = a := by rfl)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components .rbx = true := by intro _; rfl)
    (look : zeroTable.lookup a = some (.reg sh) := by decide)
    (lookN : zeroTable.lookup next.toNat = some (.reg sh) := by decide) :
    StepOk ZG zeroTable a :=
  keepStep zeroTable a next sh .rbx
    (fun inv active step pc => by
      have eff := fEff row inv active step (pc.trans rowpc.symm)
      exact ⟨eff.rip.trans (rip _), kept_of_effect eff (only _)⟩)
    (keepMove sh .rbx) look lookN

set_option maxHeartbeats 4000000 in
theorem zeroSteps : ∀ a ∈ zeroSrc, StepOk ZG zeroTable a := by
  simp only [zeroSrc, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨s_0a0,
    keepRow F4011a0P07.row4030a5 0x4030a5 0x4030aa .z,
    keepRow F4011a0P07.row4030aa 0x4030aa 0x4030af .z,
    keepRow F4011a0P07.row4030af 0x4030af 0x4030b4 .z,
    keepRow F4011a0P07.row4030b4 0x4030b4 0x4030b9 .z,
    keepRow F4011a0P07.row4030b9 0x4030b9 0x4030be .z,
    keepRow F4011a0P07.row4030be 0x4030be 0x4030c3 .z,
    keepRow F4011a0P07.row4030c3 0x4030c3 0x4030c8 .z,
    keepRow F4011a0P07.row4030c8 0x4030c8 0x4030cc .z,
    s_0cc, s_0d0,
    jccStep zeroTable (.jcc8 5 0xcd) 0x4030d6 5 (some .z) none⟩

set_option maxRecDepth 200000 in
theorem zeroSweep : All.allEntries.all (intoOk zeroSrc (zeroTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem zeroCalls : successors.all (callBack zeroSrc (zeroTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem zeroOk : tableOk zeroTable = true := by decide +kernel

theorem zeroInvS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Inv ZG zeroTable s :=
  inv_ofS zeroTable zeroSrc (fun a mem => StepOk.src (@zeroSteps a mem)) zeroSweep zeroCalls zeroOk inv src

/-! ### The stores -/

theorem store_withinS {pc k : BitVec 64} (spec : WriteSpec pc (.regIdx 3 0 0 k 1)) (kn : Nat)
    (bnd : ∀ x, x % 8 = 7 → x ≤ 0x2fff →
      0x44e040 ≤ (0x44e040 + x + kn) % 0x10000000000000000 ∧
      (0x44e040 + x + kn) % 0x10000000000000000 + 1 ≤ 0x451040)
    (look : zeroTable.lookup pc.toNat = some (.reg .z) := by decide)
    (lo : 0x402bdf ≤ pc.toNat := by decide) (hi : pc.toNat ≤ 0x4030d6 := by decide)
    (kv : k.toNat = kn := by rfl) : StoreWithinOf SourceFacts pc.toNat 0x44e040 0x451040 :=
  within_regIdx0_of spec (fun {h s w} inv src active at_ => by
    have c := clause_at (zeroInvS inv src) active
    rw [at_] at c
    have g : ZG .z (vals (ctxOf s)) := sourceReg look c
    simp only [ZG, vals] at g
    have n : s.RIP.toNat = pc.toNat := by rw [at_]
    have rb := Session.Src.rbx_at _ (Nat.le_refl _) inv src (ctxOf s) (PhaseSrc.here_of active)
      ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel, by show 0x402bdf ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    change s.regValue .rbx = 0x44e040 at rb
    have gb : (gpr64 s 3).toNat = 0x44e040 := by
      show (s.regValue .rbx).toNat = _
      rw [rb]; rfl
    have ga : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, gb, ga, kv]
    have r := bnd _ g.1 g.2
    omega) (by decide)

def storePCs : List Nat :=
  [0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8]

/-- Every store of the zero loop lies in `[0x44e040, 0x451040)`. -/
theorem zero_withinS : ∀ pc ∈ storePCs, StoreWithinOf SourceFacts pc 0x44e040 0x451040 := by
  intro pc mem
  simp only [storePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact store_withinS W4011a0P07.write4030a5 0xfffffffffffffff9 (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030aa 0xfffffffffffffffa (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030af 0xfffffffffffffffb (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030b4 0xfffffffffffffffc (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030b9 0xfffffffffffffffd (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030be 0xfffffffffffffffe (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030c3 0xffffffffffffffff (fun _ _ _ => by omega)
  · exact store_withinS W4011a0P07.write4030c8 0 (fun _ _ _ => by omega)

end Zero
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
