import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkHeaders
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.ReplyRegionFrames
import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # Slice C: `PostForkNumbers`

After the fork call or the no-child cleanup, and before the next site header, PID 1 issues only
`read`, `close`, `fork`, `wait4`, `kill` and `clock_nanosleep`. The proof is a "kept since" row
(`PostFork.postForkRow`): the backward closure from every other wrapper `SYSCALL`, stopped at the
other headers and the entry point. At a saved call with another number, the row's `Since` gives the
last anchor step before it and says PID 1 stood on no header but anchors since. The last header
of the history is then an anchor, or lies before an anchor step at the entry point; neither is
the fork call or the no-child cleanup, which `¬ Prepare` and the launch site demand.

`header_of_since` is that argument for any such row; `OtherSleep.lean` reuses it for `SleepSite`.

The dead positions of the row:
* the child arm 0x404444 of the fork test: PID 1 never runs it (`ParentSkipsChildArm`, premise);
* the fork call and the no-child cleanup under a `record_phase` caller other than the launch
  0x400eca: `reply_region_frames` puts the launch's frames under both.

The entry anchor needs `EntryFirst` (proved in `EntryFirst.lean`): the entry stub runs before any
header. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

/-- Premise (fork completion): PID 1 never stands at
the child arm 0x404444 of the fork test: the JE at 0x4037b3 branches on ZF = (fork result == 0),
and the parent's fork result is nonzero. `ChildArm.lean` derives it from the ZF fact alone
(`parentSkipsChildArm`, premise `ParentForkFlags`). -/
def ParentSkipsChildArm : Prop :=
  ∀ {h s w}, Invariant installed h s w → ¬ parentAt s 0x404444

namespace PostFork

/-! ## The dead positions -/

theorem never_child (child : ParentSkipsChildArm) : Never ⟨0x404444, 0x404444, []⟩ := by
  intro h s w inv parts _ ctx here on
  obtain ⟨lo, hi, _⟩ := on
  have pc : ctx.RIP.toNat = 0x404444 := Nat.le_antisymm hi lo
  rcases here with vis | ⟨task, entry, found, carries, rfl⟩
  · exact child inv ⟨ctx, vis, BitVec.eq_of_toNat_eq pc⟩
  · obtain ⟨site, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
    have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
      change entry.returnPoint.rip - (2 : BitVec 64) = site
      rw [ret]
      exact BitVec.add_sub_cancel _ _
    rw [rip] at pc
    have m := sys_toNat regs.site
    rw [pc] at m
    exact (by decide : (0x404444 : Nat) ∉ Coverage.syscallRows.map Prod.fst) m

private theorem coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local

private theorem machine : Receive.ReachedMachineInv := fun inv => reached_machineInv inv

/-- In the launch's part of `gate_phase` the two outer frames are the launch's. -/
theorem launch_frames {h s w p} (inv : Invariant installed h s w) (atP : parentAt s p)
    (zone : inReplyRegion p = true) :
    [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) :=
  reply_region_frames (Census.switchBounds_of_coverage coverage Receive.pid1VisibleKept_closed
      machine) machine Receive.pid1VisibleKept_closed ZdrInstance.pid1LiveFramesOwn
    ZdrInstance.pid1RetAlignedOwn
    (reply_branch_caller_frames coverage machine Receive.pid1VisibleKept_closed) inv atP zone

theorem never_wrong {P X : Nat} (zone : inReplyRegion (BitVec.ofNat 64 P) = true)
    (small : P < 2 ^ 64) (notSys : P ∉ Coverage.syscallRows.map Prod.fst) (wrong : X ∈ wrongCallers) :
    Never ⟨P, P, [0x400020, X]⟩ := by
  intro h s w inv parts _ ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  have pc : ctx.RIP.toNat = P := Nat.le_antisymm hi lo
  rcases here with vis | ⟨task, entry, found, carries, rfl⟩
  · have atP : parentAt s (BitVec.ofNat 64 P) :=
      ⟨ctx, vis, BitVec.eq_of_toNat_eq (by rw [pc]; exact (Nat.mod_eq_of_lt small).symm)⟩
    have frames := launch_frames inv atP zone
    unfold callSites at pre
    match hcs : callStack h, pre, frames with
    | f0 :: f1 :: tail, pre, frames =>
      simp only [List.map_cons, List.cons_prefix_cons] at pre frames
      have mem1 : f1 ∈ callStack h := by rw [hcs]; simp
      obtain ⟨t, _, flow⟩ := frame_flow inv mem1
      obtain ⟨_, _, _, cont⟩ := frame_fn inv mem1
      have callX : Sub.Pid1Stack.callPC f1 = X := pre.2.1.symm
      have contE : Sub.Pid1Stack.callPC f1 + f1.length = 0x400ecf := cont.symm.trans frames.2.1.symm
      rw [contE, callX] at flow
      have bad := List.all_eq_true.mp wrong_cont _ flow
      simp [wrong] at bad
    | [], pre, _ => simp at pre
    | [_], pre, _ => simp at pre
  · obtain ⟨site, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
    have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
      change entry.returnPoint.rip - (2 : BitVec 64) = site
      rw [ret]
      exact BitVec.add_sub_cancel _ _
    rw [rip] at pc
    have m := sys_toNat regs.site
    rw [pc] at m
    exact notSys m

theorem never (child : ParentSkipsChildArm) : ∀ p ∈ postForkRow.dead, Never p := by
  have fork : inReplyRegion (BitVec.ofNat 64 0x4037a5) = true := by decide
  have noCh : inReplyRegion (BitVec.ofNat 64 0x403a61) = true := by decide
  have sysF : (0x4037a5 : Nat) ∉ Coverage.syscallRows.map Prod.fst := by decide
  have sysN : (0x403a61 : Nat) ∉ Coverage.syscallRows.map Prod.fst := by decide
  intro p mem
  simp only [postForkRow, postForkDead, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact never_child child
  all_goals first
    | exact never_wrong fork (by decide) sysF (by decide)
    | exact never_wrong noCh (by decide) sysN (by decide)

theorem holds (child : ParentSkipsChildArm) {h s w} (inv : Invariant installed h s w) :
    postForkRow.Holds h s :=
  Row.holds_regs postForkRow postForkRow_closed
    (fun _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ q
      obtain ⟨b, hb, _⟩ := q
      simp [postForkRow] at hb)
    rfl (never child) inv

end PostFork

open PostFork in
/-- Slice C: from the fork call on, PID 1's saved launch calls are `read`, `close`, `fork`,
`wait4`, `kill` and `clock_nanosleep`. -/
theorem postForkNumbers (child : ParentSkipsChildArm) (entryFirst : EntryFirst) :
    PostForkNumbers := by
  intro h s w task entry nr inv saved notPrep
  have mi := reached_machineInv inv
  have carries : Coverage.Carries task.phase entry := by
    rcases saved.saved with ph | ⟨wait, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
  obtain ⟨site, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries mi saved.found carries
  have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
    change entry.returnPoint.rip - (2 : BitVec 64) = site
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨wait, ph⟩ <;>
      simp [saved.found, ph, Task.Phase.isUser]
  refine Decidable.byContradiction fun bad => ?_
  have row : (site.toNat, nr) ∈ Coverage.syscallRows := saved.number ▸ regs.row
  obtain ⟨p, mem, chain, lo, hi⟩ := live_of_bad _ row bad
  have since := holds child inv _ (.inr ⟨task, entry, saved.found, carries, rfl⟩)
    ⟨p, mem, by change p.lo ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat; rw [rip]; exact lo,
      by change (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ p.hi; rw [rip]; exact hi,
      by rw [chain]; exact List.nil_prefix⟩
  obtain ⟨t, hT, hd⟩ := header_of_site saved.site off
  have anchors : ∀ p ∈ postForkRow.anchors,
      p.lo = p.hi ∧ ((p.lo = 0x400000 ∧ EntryFirst) ∨ p.lo ∈ headerNats) := fun p m =>
    ⟨(anchors_ok p m).1, (anchors_ok p m).2.imp_left fun e => ⟨e, entryFirst⟩⟩
  rcases launch_rip hT with l | f | n
  · exact notPrep (by
      unfold Prepare
      rw [hd]
      exact congrArg some (BitVec.eq_of_toNat_eq l))
  · exact header_of_since since anchors rfl off hd (by rw [f]; decide +kernel)
      (by rw [f]; exact away_fork)
  · exact header_of_since since anchors rfl off hd (by rw [n]; decide +kernel)
      (by rw [n]; exact away_noChild)

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
