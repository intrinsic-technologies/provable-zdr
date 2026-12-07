import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubKeeps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # The record scrub and exit wipe at a source state

The phase-loop induction supplies the source facts at each earlier instruction. The scrub reads
the frame length at its setup instruction. The exit wipe reads the session pointer before the
AES call and carries the two resulting registers across that call. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov Sub.Kept

private def mapRows {α β : Type} (f : α → β) (rows : List (Nat × α)) : List (Nat × β) :=
  rows.map fun row => (row.1, f row.2)

private theorem lookup_mapRows {α β : Type} (f : α → β) (rows : List (Nat × α)) (pc : Nat) :
    (mapRows f rows).lookup pc = (rows.lookup pc).map f := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨a, value⟩ := row
    simp only [mapRows, List.map_cons, List.lookup_cons]
    split <;> first | rfl | exact ih

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Scrub

private def regClause (r : RegShape) (v : PhaseLoops.Vals) : Prop :=
  RegFact r (v .rax) (v .rcx) (v .r14)

private def loopShape : Shape → PhaseLoops.Shape RegShape
  | .reg r => .reg r
  | .jcc cc t f => .jcc cc t f

private theorem loopClause (pc : Nat) (ctx : Ctx) :
    PhaseLoops.Clause regClause (mapRows loopShape shapeTable) pc ctx = Clause pc ctx := by
  unfold PhaseLoops.Clause Clause
  rw [lookup_mapRows]
  cases shapeTable.lookup pc with
  | none => rfl
  | some sh =>
    cases sh with
    | reg r => rfl
    | jcc cc t f => cases t <;> cases f <;> rfl

/-- The scrub register bounds from the current state's archive and the length at scrub entry. -/
theorem inv_ofS
    (len : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP = 0x4010ef → (s.regValue .r14).toNat ≤ 0x100010)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Inv s := by
  intro ctx vis
  rw [← loopClause]
  refine PhaseLoops.inv_ofS (mapRows loopShape shapeTable) srcNat ?_ ?_ ?_ ?_ inv src ctx vis
  · intro a member h s w i u es source sf _ active step pc c
    rw [loopClause] at c ⊢
    apply allStepsAt member source active step pc c
    rintro rfl
    exact len source sf active (BitVec.eq_of_toNat_eq pc)
  all_goals decide +kernel

end Scrub

namespace Wipe
open Tail (ctxOf)

private def regClause (r : RegShape) (v : PhaseLoops.Vals) : Prop :=
  RegFact r ⟨v .rax, v .rdx, v .r14, v .rcx, v .r15, v .r9⟩

private def loopShape : Shape → PhaseLoops.Shape RegShape
  | .reg r => .reg r
  | .jcc cc t f => .jcc cc t f

private theorem loopClause (tbl : Table) (pc : Nat) (ctx : Ctx) :
    PhaseLoops.Clause regClause (mapRows loopShape tbl) pc ctx = Clause tbl pc ctx := by
  unfold PhaseLoops.Clause Clause
  rw [lookup_mapRows]
  cases tbl.lookup pc with
  | none => rfl
  | some sh =>
    cases sh with
    | reg r => rfl
    | jcc cc t f => cases t <;> cases f <;> rfl

/-- The exit wipe at the instructions through the AES call. -/
theorem preInvS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Inv preTable s := by
  intro ctx vis
  rw [← loopClause]
  refine PhaseLoops.inv_ofS (mapRows loopShape preTable) preSrc ?_ ?_ ?_ ?_ inv src ctx vis
  · intro a member h s w i u es source sf _ active step pc c
    rw [loopClause] at c ⊢
    apply preStepsAt member source active step pc c
    rintro rfl
    exact Session.Src.rbxAnchors source sf active (.inr (.inl (BitVec.eq_of_toNat_eq pc)))
  all_goals decide +kernel

/-- The kept row carries the registers from the end of the pre-call walk to the continuation. -/
theorem atContS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40139d) :
    s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
      (s.regValue .r15).toNat ≤ 0x100010 := by
  have ripN : (ctxOf s).RIP.toNat = 0x40139d := by
    change s.RIP.toNat = _
    rw [pc]
    rfl
  have row := Row.holds_regs_src Phase.rowT Phase.t_closed (fun _ mem => by simp [Phase.rowT] at mem)
    rfl (fun _ mem => by simp [Phase.rowT] at mem) inv src
  obtain ⟨h0, e, w0, rest, i, cut, inv0, dec, sel, anch, regs, _⟩ :=
    row (ctxOf s) (PhaseSrc.here_of active)
      ⟨⟨0x401398, 0x40139d, []⟩, by simp [Phase.rowT], by show 0x401398 ≤ _; omega,
        by show _ ≤ 0x40139d; omega, List.nil_prefix⟩
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · simp only [Phase.rowT, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst p
    have rip : e.before.RIP = 0x401395 := PhaseSrc.pc_of_at rfl rfl lo hi
    have step := PhaseSrc.anchor_step inv cut dec
    have before := preInvS inv0 (src_prefix src cut) (ctxOf e.before)
      (Control.activeContext sel.1 sel.2)
    have ip : e.before.RIP.toNat = 0x401395 := by
      rw [rip]
      rfl
    change Clause preTable e.before.RIP.toNat (ctxOf e.before) at before
    rw [ip] at before
    have after := s_395 inv0 sel step ip before
    have next : e.after.RIP = 0x401398 := (Tail.effectAt F4011a0P00.row401395 inv0 sel step rip).rip
    rw [next] at after
    obtain ⟨lo15, hi15, r14⟩ : RegFact .fifteen (vals (ctxOf e.after)) :=
      sourceReg .fifteen (by decide) after
    have eq14 : s.regValue .r14 = e.after.regValue .r14 := regs .r14 (by simp [Phase.rowT])
    have eq15 : s.regValue .r15 = e.after.regValue .r15 := regs .r15 (by simp [Phase.rowT])
    rw [eq14, eq15]
    exact ⟨BitVec.eq_of_toNat_eq r14, lo15, Nat.le_of_lt_succ hi15⟩
  · simp [Phase.rowT] at mem

/-- The exit wipe's register bounds at every store after the AES call. -/
theorem postInvS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Inv postTable s := by
  intro ctx vis
  rw [← loopClause]
  refine PhaseLoops.inv_ofS (mapRows loopShape postTable) postSrc ?_ ?_ ?_ ?_ inv src ctx vis
  · intro a member h s w i u es source sf _ active step pc c
    rw [loopClause] at c ⊢
    apply postStepsAt member source active step pc c
    rintro rfl
    exact atContS source sf active (BitVec.eq_of_toNat_eq pc)
  all_goals decide +kernel

end Wipe
end ProvableZdr.Gate.Proof.Pid1Entries
