import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Contracts.Receive.WeightsControl

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86Proofs
open CallSetup Sub.Kept Pid1FdSources Receive

private def guardRow : Row where
  anchors := [.at 0x4031ee]
  live := [⟨0x4031f2,0x403200,[]⟩]

private theorem guard_closed : guardRow.closed = true := by kept_closed guardRow

private def outsidePCs : List (BitVec 64) := [0x4031e0,0x403206,0x4057dd]

private inductive GuardAt (ip ax room flags : BitVec 64) : Prop where
  | start (pc : ip = 0x4031ee)
  | retry (pc : ip = 0x4031f2) (equal : ax = -4 → condHolds 4 (StatusFlags.ofRFLAGS flags) = true)
  | testSign (pc : ip = 0x4031f4) (different : ax ≠ -4)
  | signed (pc : ip = 0x4031f7) (different : ax ≠ -4)
      (flag : condHolds 14 (StatusFlags.ofRFLAGS flags) = decide (ax.toInt ≤ 0))
  | cmpSize (pc : ip = 0x4031fd) (positive : 0 < ax.toInt)
  | unsigned (pc : ip = 0x403200) (positive : 0 < ax.toInt)
      (flag : condHolds 2 (StatusFlags.ofRFLAGS flags) = decide (room.toNat < ax.toNat))
  | exit (pc : ip ∈ outsidePCs)

private def GuardTrace (s : KernelState) : Prop :=
  Control.selected s ∧ GuardAt s.RIP (s.regValue .rax) (s.regValue .r15) s.RFLAGS

set_option quotPrecheck false
local notation "testKeepsRegs" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.kp_nil

private theorem nonpos_bits (x : BitVec 64) :
    ((x == 0) || (x.msb != false)) = decide (x.toInt ≤ 0) := by
  by_cases zero : x = 0
  · subst x; decide
  have ne : x.toInt ≠ 0 := by
    intro h
    apply zero
    apply BitVec.toInt_inj.mp
    exact h
  rw [BitVec.msb_eq_toInt]
  simp only [beq_eq_false_iff_ne.mpr zero,Bool.false_or,Bool.bne_false]
  by_cases neg : x.toInt < 0
  · simp [neg,Int.le_of_lt neg]
  · have pos : ¬ x.toInt ≤ 0 := by omega
    simp [neg,pos]

private theorem guard_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GuardTrace s) (inside : s.RIP ∉ outsidePCs) (step : Engine.step P s d = .next u es) :
    GuardTrace u := by
  obtain ⟨sel,tag⟩ := old
  by_cases run : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := run
    have m := inv.endpoint.refined.machine
    cases tag with
    | start pc =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step4031ee m sel pc step
      have holds := (WeightsRowsB.row4031ee.step m sel pc step).1
      have ax : u.regValue .rax = s.regValue .rax := testKeepsRegs holds rfl 0
      refine ⟨on,.retry ip (fun same => ?_)⟩
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - (0xfc : BitVec 8).signExtend 64 == 0) :=
        holds.flags.2.2.2.1
      rw [zf,← ax,same]; decide
    | retry pc equal =>
      obtain ⟨_,on,regs,_,dest⟩ := weights_jcc_exact (pc := 0x4031f2) (f := .jcc8 4 0xec)
        (List.getElem_mem (l := weightsJumps) (n := 28) (by decide)) m sel pc step
      dsimp only at dest
      split at dest
      · exact ⟨on,.exit (dest ▸ (by decide))⟩
      · rename_i notEqual
        have ax : u.regValue .rax = s.regValue .rax := by simp [X86.State.regValue,regs]
        exact ⟨on,.testSign dest (fun eq => notEqual (equal (ax.symm.trans eq)))⟩
    | testSign pc different =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step4031f4 m sel pc step
      have holds := (WeightsRowsB.row4031f4.step m sel pc step).1
      have ax : u.regValue .rax = s.regValue .rax := testKeepsRegs holds rfl 0
      refine ⟨on,.signed ip (ax ▸ different) ?_⟩
      change ((StatusFlags.ofRFLAGS u.RFLAGS).ZF ||
        ((StatusFlags.ofRFLAGS u.RFLAGS).SF != (StatusFlags.ofRFLAGS u.RFLAGS).OF)) = _
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax &&& s.regValue .rax) == 0) := holds.flags.2.2.2.1
      have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := holds.flags.2.2.2.2.1
      have ofl : (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := holds.flags.2.2.2.2.2
      rw [zf,sf,ofl,ax,BitVec.and_self]
      exact nonpos_bits _
    | signed pc different flag =>
      obtain ⟨_,on,regs,_,dest⟩ := weights_jcc_exact (pc := 0x4031f7) (f := .jcc32 14 0x000025e0)
        (List.getElem_mem (l := weightsJumps) (n := 29) (by decide)) m sel pc step
      dsimp only at dest
      split at dest
      · exact ⟨on,.exit (dest ▸ (by decide))⟩
      · rename_i no
        rw [flag,decide_eq_true_eq] at no
        have ax : u.regValue .rax = s.regValue .rax := by simp [X86.State.regValue,regs]
        exact ⟨on,.cmpSize dest (ax ▸ (by omega))⟩
    | cmpSize pc positive =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step4031fd m sel pc step
      have holds := (WeightsRowsB.row4031fd.step m sel pc step).1
      have ax : u.regValue .rax = s.regValue .rax := testKeepsRegs holds rfl 0
      have bound : u.regValue .r15 = s.regValue .r15 := testKeepsRegs holds rfl 15
      refine ⟨on,.unsigned ip (ax ▸ positive) ?_⟩
      rw [ax,bound]; exact holds.flags.1
    | unsigned pc _ _ =>
      obtain ⟨_,on,_,_,dest⟩ := weights_jcc_exact (pc := 0x403200) (f := .jcc32 2 0x000025d7)
        (List.getElem_mem (l := weightsJumps) (n := 30) (by decide)) m sel pc step
      dsimp only at dest
      split at dest <;> exact ⟨on,.exit (dest ▸ (by decide))⟩
    | exit pc => exact (inside pc).elim
  · have away : ¬ ChildWindow s.RIP.toNat := by
      cases tag with
      | exit pc => exact (inside pc).elim
      | _ pc => rw [pc]; decide
    have noChild : outstandingChild h = none := by
      cases child : outstandingChild h with
      | none => rfl
      | some tid => exact (away (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim
    have solo := solo_of_selected inv sel noChild
    obtain ⟨q,_,_⟩ := Launch.nonrun_solo_silent_prep src.machine solo (fun i eq => run ⟨i,eq⟩) step
    refine ⟨selected_of_solo (q.view.solo solo),?_⟩
    have ip : u.RIP = s.RIP := (congrArg (·.RIP) q.view.cpu).trans rfl
    have reg (r : X86.Syntax.Reg) : u.regValue r = s.regValue r :=
      (congrArg (fun t : KernelState => t.regValue r) q.view.cpu).trans rfl
    have fl : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) q.view.cpu).trans rfl
    rw [ip,reg,reg,fl]; exact tag

/-- The taken error branch records a nonpositive, non-EINTR return or a positive
return larger than the write request saved in R15. -/
theorem write_error_guard_values {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (guard : s.RIP = 0x4031f7 ∨ s.RIP = 0x403200)
    (step : Engine.step P s (.run i) = .next u es) (err : u.RIP = 0x4057dd) :
    ((s.regValue .rax).toInt ≤ 0 ∧ s.regValue .rax ≠ -4) ∨
    (0 < (s.regValue .rax).toInt ∧ (s.regValue .r15).toNat < (s.regValue .rax).toNat) := by
  have live : ∃ p ∈ guardRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_cons_self,by change 0x4031f2 ≤ s.RIP.toNat; rcases guard with a | a <;> rw [a] <;> decide,
      by change s.RIP.toNat ≤ 0x403200; rcases guard with a | a <;> rw [a] <;> decide,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,k,cut,prior,dec,active,anchor,_,_,stay,_⟩ :=
    Row.holds_regs_src guardRow guard_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m)
      inv src _ (here_capture on) live
  have start : e.before.RIP = 0x4031ee := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl : p = .at 0x4031ee := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases bad
  have trace : GuardTrace s := by
    apply after_anchor (C := fun _ t => GuardTrace t) inv cut (guard_step prior (src_at src cut)
      ⟨active,.start start⟩ (by rw [start]; decide) (step_at inv cut))
    intro p x t split old
    have atX : h = (g ++ e :: p) ++ x :: t := by simp [cut,split]
    obtain ⟨_,atInv⟩ := inv_at inv atX
    refine guard_step atInv (src_at src atX) old ?_ (step_at inv atX)
    intro off
    have measured : outsidePCs.all (fun ip => ReleasePC.reached ip.toNat) = true := by decide +kernel
    have disjoint : (guardRow.live ++ guardRow.anchors).all
        (fun q => outsidePCs.all (fun ip => !q.has ip.toNat)) = true := by decide +kernel
    obtain ⟨span,mem,pos⟩ := stay p x t split _ (here_capture old.1) (List.all_eq_true.mp measured _ off)
    have has : span.has x.before.RIP.toNat = true := has_of_on pos
    have outside := List.all_eq_true.mp (List.all_eq_true.mp disjoint _ mem) _ off
    simp [has] at outside
  have tag := trace.2
  have m := inv.endpoint.refined.machine
  rcases guard with pc | pc
  · have dest := (weights_jcc_exact (pc := 0x4031f7) (f := .jcc32 14 0x000025e0)
      (List.getElem_mem (l := weightsJumps) (n := 29) (by decide)) m on pc step).2.2.2.2
    dsimp only at dest
    split at dest
    · rename_i taken
      rw [pc] at tag
      cases tag with
      | signed _ different flag => exact .inl ⟨of_decide_eq_true (flag ▸ taken),different⟩
      | exit a => exact absurd a (by decide)
      | _ a => exact absurd a (by decide)
    · exact absurd (err.symm.trans dest) (by decide)
  · have dest := (weights_jcc_exact (pc := 0x403200) (f := .jcc32 2 0x000025d7)
      (List.getElem_mem (l := weightsJumps) (n := 30) (by decide)) m on pc step).2.2.2.2
    dsimp only at dest
    split at dest
    · rename_i taken
      rw [pc] at tag
      cases tag with
      | unsigned _ positive flag => exact .inr ⟨positive,of_decide_eq_true (flag ▸ taken)⟩
      | exit a => exact absurd a (by decide)
      | _ a => exact absurd a (by decide)
    · exact absurd (err.symm.trans dest) (by decide)

end ProvableZdr.Gate.Proof.Sub.KfProvenance
