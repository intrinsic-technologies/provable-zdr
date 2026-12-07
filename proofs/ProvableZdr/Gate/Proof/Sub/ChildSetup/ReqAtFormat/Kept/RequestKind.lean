import ProvableZdr.Gate.Proof.Sub.Kept.R14Steps
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Receive Sub.Kept

private def pairPath (p q : BitVec 64) : InstructionPath :=
  ⟨fun i => (#[p, q] : Array (BitVec 64))[i]?.getD 0, 1⟩

/-- Recover the preceding parent instruction, including its flags across any
intervening idle decisions, from this history's transfer archive. -/
theorem preceding {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (p q : BitVec 64) (ip : s.RIP = q)
    (clear : ProtectedInterior (pairPath p q)) (single : q.toNat ∉ ReleasePC.repeatString)
    (away : q ≠ 0x400000) :
    ∃ g e tail j v, h = g ++ e :: tail ∧ Invariant installed g e.before v ∧
      e.decision = .run j ∧ Control.selected e.before ∧ e.before.RIP = p ∧
      Engine.step P e.before (.run j) = .next e.after e.events ∧
      (∀ x ∈ tail, parentInstruction x = none) ∧
      (Control.selected e.after → Machine.ThreadContext.capture s = Machine.ThreadContext.capture e.after) := by
  have pos : parentAt s ((pairPath p q).pc (pairPath p q).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, cut, seq, _⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps ProvableZdr.Gate.Proof.Sub.Kept.R14.visible_history_of_prior)
      src.extra.transfers inv clear
      (fun j => by cases j using Fin.cases with | zero => exact single | succ k => exact k.elim0)
      (fun j hj => by
        obtain rfl : j = 0 := by change j < 1 at hj; omega
        exact away) pos
  change suffix.filterMap parentInstruction = [p] at seq
  obtain ⟨before, e, tail, rfl, _, ran, quiet⟩ := List.filterMap_eq_cons_iff.mp seq
  have idle := List.filterMap_eq_nil_iff.mp quiet
  have split : h = (pre ++ before) ++ e :: tail := by rw [cut]; simp
  obtain ⟨j, decision, selected, atPC⟩ := parentInstruction_source ran
  obtain ⟨v, prior⟩ := inv.prefix (pre ++ before).length e (by simp [split])
  have archived : Invariant installed (pre ++ before) e.before v := by
    simpa only [split, List.take_left] using prior
  obtain ⟨step, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  refine ⟨_, e, tail, j, v, split, archived, decision, selected, atPC, decision ▸ step, idle, ?_⟩
  intro selectedAfter
  exact (privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps ProvableZdr.Gate.Proof.Sub.Kept.R14.ctx_of_selected_idle)
    Receive.pid1VisibleKept_closed src.prefixMachine inv (front := pre ++ before) (back := [])
    (by simpa only [List.append_nil] using split)
    selectedAfter idle path active

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Passing the request/end guard rules out the reply opcode in R12D. -/
theorem requestOpcode {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400e89) : (s.regValue .r12).setWidth 32 ≠ 130 := by
  obtain ⟨_,b,_,_,_,cb,ib,_,sb,pb,rb,_,afterB⟩ := preceding inv src on 0x400e83 _ pc
    (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have jb := JumpForm.step (.jcc32 5 0x1d3) ib.endpoint.refined.machine sb
    (by rw [pb]; decide) (by rw [pb]; decide) (by rw [pb]; decide +kernel) rb
  have ctxB := afterB (selected_of_tables sb (by unfold KernelTables; rw [jb.1]))
  obtain ⟨zf,keepB⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude ProvableZdr.Gate.Proof.Receive.step_400e83_fallthrough)
      ib.endpoint.refined.machine sb pb rb ((congrArg Machine.ThreadContext.RIP ctxB).symm.trans pc)
  obtain ⟨_,c,_,_,_,cc,ic,_,sc,pc',rc,_,afterC⟩ := preceding ib (src_prefix src cb) sb 0x400e80 _ pb
    (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have ec := (ReqEndRows.row400e80.step ic.endpoint.refined.machine sc pc' rc).1
  have ctxC := afterC (selected_of_tables sc (kernelTables_of_effect ec))
  have flags : b.before.RFLAGS = c.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS ctxC
  rw [flags] at zf
  have cmp : (StatusFlags.ofRFLAGS c.after.RFLAGS).ZF =
      (cmpSpec ((c.before.regValue .rax).setWidth 32) 6).ZF := ec.flags.2.2.2.1
  rw [cmp] at zf
  obtain ⟨_,o,_,_,_,co,io,_,so,po,ro,_,afterO⟩ := preceding ic (src_prefix (src_prefix src cb) cc)
    sc 0x400e7d _ pc' (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have eo := (ReqEndRows.row400e7d.step io.endpoint.refined.machine so po ro).1
  have ctxO := afterO (selected_of_tables so (kernelTables_of_effect eo))
  obtain ⟨_,m,_,_,_,_,im,_,sm,pm,rm,_,afterM⟩ := preceding io
    (src_prefix (src_prefix (src_prefix src cb) cc) co) so 0x400e7a _ po
    (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have em := (ReqEndRows.row400e7a.step im.endpoint.refined.machine sm pm rm).1
  have ctxM := afterM (selected_of_tables sm (kernelTables_of_effect em))
  have mov : m.after.regValue .rax = ((m.before.regValue .r12).setWidth 32).setWidth 64 := em.writes
  have orVal : o.after.regValue .rax = (((o.before.regValue .rax).setWidth 32) ||| (4 : BitVec 32)).setWidth 64 :=
    eo.writes
  have keepC : c.after.regValue .r12 = c.before.regValue .r12 :=
    ec.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have keepO : o.after.regValue .r12 = o.before.regValue .r12 :=
    eo.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have keepM : m.after.regValue .r12 = m.before.regValue .r12 :=
    em.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  let gpr (g : X86.Syntax.Reg) := fun (t : Machine.ThreadContext) => t.get g
  have regs : s.regValue .r12 = m.before.regValue .r12 :=
    (congrArg (gpr .r12) ctxB).trans (keepB.trans ((congrArg (gpr .r12) ctxC).trans
      (keepC.trans ((congrArg (gpr .r12) ctxO).trans (keepO.trans ((congrArg (gpr .r12) ctxM).trans keepM))))))
  have axO : c.before.regValue .rax = o.after.regValue .rax := congrArg (gpr .rax) ctxO
  have axM : o.before.regValue .rax = m.after.regValue .rax := congrArg (gpr .rax) ctxM
  rw [axO, orVal, axM, mov, ← regs] at zf
  intro wrong
  rw [wrong] at zf
  contradiction

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
