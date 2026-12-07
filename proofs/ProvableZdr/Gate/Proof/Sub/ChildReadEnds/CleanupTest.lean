import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitReap
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Census.Rows.F400400

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86 X86Proofs CallSetup Census Census.Prov Kept

/-- The word read by Request::cleanup is nonzero whenever the outstanding child
still has a task. The address is the effective address of the actual load. -/
def CleanupLoadNonzero : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → s.external.task? tid = some t →
    Control.selected s → s.RIP = 0x40040e → memLoad s.external (s.regValue .rdi + 0x18) 64 ≠ 0

private theorem previous_own {h s u i es} {dst prev : BitVec 64}
    (src : SourceFacts (h ++ [⟨s,.run i,u,es⟩]) u) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u dst)
    (lo : 0x400000 < dst.toNat) (hi : dst.toNat < 0x407000)
    (adj : previousStart dst.toNat = some prev.toNat) (direct : markedBranchTarget dst.toNat = false)
    (single : dst.toNat ∉ ReleasePC.repeatString) (table : dst.toNat ∉ indirectTargets)
    (saved : savedContinuation dst.toNat = false)
    (crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ dst.toNat) : s.RIP = prev := by
  let e : Edge := ⟨s,.run i,u,es⟩
  have record : parentInstruction e = some s.RIP := by simp [e, parentInstruction, sel.1, sel.2]
  by_cases live : Control.LiveCrypto h s
  · rcases live_gate_arrival live step arrived (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,call⟩
    · rw [same.1] at record; contradiction
    · exact (crypto _ call.call rfl).elim
  have tf := src.extra.transfers (pre := h) (e := e) (post := []) rfl live
    (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi arrived
  cases tf with
  | idle quiet _ => rw [quiet] at record; contradiction
  | next before ran _ adjacent =>
    obtain rfl := Option.some.inj (ran.symm.trans record)
    exact BitVec.eq_of_toNat_eq (Option.some.inj (adjacent.symm.trans adj))
  | direct low high encoded =>
    exact Bool.noConfusion ((relative_branch_marked low high encoded (Nat.le_of_lt lo) hi).symm.trans direct)
  | repeated site => exact (single site).elim
  | indirect site => exact (table site).elim
  | continuation word => exact Bool.noConfusion (word.symm.trans saved)

def CleanupTestState (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx →
    (ctx.RIP = 0x400412 → ctx.get .r14 ≠ 0) ∧
    (ctx.RIP = 0x400415 → (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false)

/-- Carry the tested value and condition flag across this step, using the
word at the source only when PID 1 runs the load. -/
theorem cleanupTest_advance {h s w u d es} (prior : Invariant installed h s w) (before : SourceFacts h s)
    (facts : SourceFacts (h ++ [⟨s,d,u,es⟩]) u) (step : Engine.step P s d = .next u es)
    (load : Control.selected s → s.RIP = 0x40040e → memLoad s.external (s.regValue .rdi + 0x18) 64 ≠ 0)
    (old : CleanupTestState s) : CleanupTestState u := by
  intro ctx vis
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, sel⟩ := own
    constructor
    · intro dst
      have pc : s.RIP = 0x40040e := previous_own (dst := 0x400412) facts sel step ⟨ctx,vis,dst⟩
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      obtain ⟨row, _⟩ := F400400.step40040e prior sel pc step
      have sel' : Control.selected u := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
      obtain rfl := here_selected sel' (.inl vis)
      have word : u.regValue .r14 = memLoad s.external (s.regValue .rdi + 0x18) 64 :=
        (F400400.row40040e.step prior.endpoint.refined.machine sel pc step).1.writes
      change u.regValue .r14 ≠ 0
      rw [word]
      exact load sel pc
    · intro dst
      have pc : s.RIP = 0x400412 := previous_own (dst := 0x400415) facts sel step ⟨ctx,vis,dst⟩
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      obtain ⟨row, _⟩ := F400400.step400412 prior sel pc step
      have sel' : Control.selected u := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
      obtain rfl := here_selected sel' (.inl vis)
      have nz : s.regValue .r14 ≠ 0 := (old _ (Control.activeContext sel.1 sel.2)).1 pc
      have test : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r14 &&& s.regValue .r14) == 0) :=
        (F400400.row400412.step prior.endpoint.refined.machine sel pc step).1.flags.2.2.2.1
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
      rw [test, BitVec.and_self]
      exact beq_eq_false_iff_ne.mpr nz
  · obtain ⟨frame, _⟩ := nonPid1Frame_step Pid1Stack.handlers prior before.machine step
      (fun i dec sel => own ⟨i, dec, sel⟩)
    rcases frame.visible ctx vis with prev | ⟨t, entry, v, found, carries, rfl⟩
    · exact old _ prev
    · obtain ⟨pc, rip, regs, _⟩ := Pid1Stack.measured_of_carries before.machine found carries
      obtain ⟨_, small, _⟩ := syscall_fn regs.row
      have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
        rw [syscallComplete_rip, rip]
        exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      have clear : ∀ r ∈ Coverage.syscallRows, r.1 + 2 ≠ 0x400412 ∧ r.1 + 2 ≠ 0x400415 := by decide
      obtain ⟨a, b⟩ := clear _ regs.row
      exact ⟨fun dst => (a (back.symm.trans (congrArg BitVec.toNat dst))).elim,
        fun dst => (b (back.symm.trans (congrArg BitVec.toNat dst))).elim⟩

private theorem cleanupTestState (load : CleanupLoadNonzero) {h s w tid t} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (out : outstandingChild h = some tid) (task : s.external.task? tid = some t) :
    CleanupTestState s := by
  apply liveChild_induction (fun _ z _ => CleanupTestState z) _ _ inv src out task
  · intro h s w u v d es c tid t prior before _ _ step call who nr _ _ ctx vis
    obtain ⟨sel, pc⟩ := fork_return_position prior before step call who nr
    obtain rfl := here_selected sel (.inl vis)
    exact ⟨fun eq => by change u.RIP = _ at eq; rw [eq] at pc; contradiction,
      fun eq => by change u.RIP = _ at eq; rw [eq] at pc; contradiction⟩
  · intro h s w u v d es tid t t' prior before after facts step was had now has old
    exact cleanupTest_advance prior before facts step (load prior before was had) old

/-- The JE falls through on the flags kept at the source of the instruction. -/
theorem cleanup_jump {h s w i u es} (inv : Invariant installed h s w) (tested : CleanupTestState s)
    (sel : Control.selected s) (rip : s.RIP.toNat = 0x400415)
    (step : Engine.step P s (.run i) = .next u es) : u.RIP.toNat ≠ 0x40045d := by
  have pc : s.RIP = 0x400415 := BitVec.eq_of_toNat_eq rip
  have zf := (tested _ (Control.activeContext sel.1 sel.2)).2 pc
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at zf
  have jump := (MTruncate.jcc8_exec (p := 0x400415) (T := 0x40045d) (F := 0x400417)
    (cc := 4) (d := 0x46) inv.endpoint.refined.machine sel pc (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) step).2.2.2
  have noJump : condHolds (4 : BitVec 4) (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
    exact zf
  rw [noJump] at jump
  rw [jump]; decide

/-- The load, TEST and JE have their measured semantics even across child
scheduling steps. Only the value in the request at the load is required. -/
theorem cleanupNonzeroBranch_of_load (load : CleanupLoadNonzero) : CleanupNonzeroBranch := by
  intro h s w tid t i u es inv src out live sel rip step
  exact cleanup_jump inv (cleanupTestState load inv src out live) sel rip step

theorem pid1ChildWaits_of_cleanupLoad (load : CleanupLoadNonzero) : Pid1ChildWaits :=
  pid1ChildWaits_of_cleanupBranch (cleanupNonzeroBranch_of_load load)

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
