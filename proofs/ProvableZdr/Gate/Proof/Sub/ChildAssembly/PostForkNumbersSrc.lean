import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EntryFirstSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.ReplyRegionFrames
import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsCore

/-! # Slice C on the source facts: `PostForkNumbersAt`

`PostForkNumbers.lean` with every premise read at one state from `SourceFacts`, so nothing here
reads the global history induction:

* `reply_region_frames_src`: `reply_region_frames_when` with the switch bounds, live frames and RET
  alignment of `Pid1Entries.Src.MainStack`, the machine invariants of `SourceFacts`, and the REP
  guard `reply_branch_caller_frames_on` from the carried transfers;
* `PostFork.holds_src`: the row on `Row.holds_regs_srcN`, whose dead spans see the source facts;
* `postForkNumbers_src`: the slice, with `entryFirst_src` for the entry anchor, from
  `ParentSkipsChildArmAt`;
* `postForkNumbers_at`: with `MTruncate.parentSkipsChildArm_src` for the child arm. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup Census

/-- `reply_region_frames` at a state with source facts. -/
theorem reply_region_frames_src {h s w p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (atP : parentAt s p) (zone : inReplyRegion p = true) :
    [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) :=
  reply_region_frames_when (fun h s => SourceFacts h s) (fun src cut => Sub.Kept.src_prefix src cut)
    (fun src => src.machine) (fun src => src.prefixMachine)
    (fun src => Pid1Entries.switchAt_of_src src) Receive.pid1VisibleKept_closed
    (fun src inv => Pid1Entries.liveFramesAt_of_src src inv)
    (fun src => Pid1Entries.retAlignedAt_of_src src)
    (fun src inv sel pc step landing => reply_branch_caller_frames_on Receive.pid1VisibleKept_closed
      src.extra.transfers src.prefixMachine inv sel pc step landing)
    inv src atP zone

end ProvableZdr.Gate.Proof

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

/-- `ParentSkipsChildArm` at a state with source facts. -/
def ParentSkipsChildArmAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ¬ parentAt s 0x404444

/-- `PostForkNumbers` at a state with source facts. -/
def PostForkNumbersAt : Prop :=
  ∀ {h s w task entry nr}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry nr →
    ¬ Prepare h s → nr ∈ [0, 3, 57, 61, 62, 230]

namespace PostFork

theorem never_child_src (child : ParentSkipsChildArmAt) : NeverSrc ⟨0x404444, 0x404444, []⟩ := by
  intro h s w src inv parts _ ctx here on
  obtain ⟨lo, hi, _⟩ := on
  have pc : ctx.RIP.toNat = 0x404444 := Nat.le_antisymm hi lo
  rcases here with vis | ⟨task, entry, found, carries, rfl⟩
  · exact child inv src ⟨ctx, vis, BitVec.eq_of_toNat_eq pc⟩
  · obtain ⟨site, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
    have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
      change entry.returnPoint.rip - (2 : BitVec 64) = site
      rw [ret]
      exact BitVec.add_sub_cancel _ _
    rw [rip] at pc
    have m := sys_toNat regs.site
    rw [pc] at m
    exact (by decide : (0x404444 : Nat) ∉ Coverage.syscallRows.map Prod.fst) m

/-- In the launch's part of `gate_phase` the two outer frames are the launch's. -/
theorem launch_frames_src {h s w p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (atP : parentAt s p) (zone : inReplyRegion p = true) :
    [0x400025, 0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) :=
  reply_region_frames_src inv src atP zone

theorem never_wrong_src {P X : Nat} (zone : inReplyRegion (BitVec.ofNat 64 P) = true)
    (small : P < 2 ^ 64) (notSys : P ∉ Coverage.syscallRows.map Prod.fst) (wrong : X ∈ wrongCallers) :
    NeverSrc ⟨P, P, [0x400020, X]⟩ := by
  intro h s w src inv parts _ ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  have pc : ctx.RIP.toNat = P := Nat.le_antisymm hi lo
  rcases here with vis | ⟨task, entry, found, carries, rfl⟩
  · have atP : parentAt s (BitVec.ofNat 64 P) :=
      ⟨ctx, vis, BitVec.eq_of_toNat_eq (by rw [pc]; exact (Nat.mod_eq_of_lt small).symm)⟩
    have frames := launch_frames_src inv src atP zone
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

theorem never_src (child : ParentSkipsChildArmAt) : ∀ p ∈ postForkRow.dead, NeverSrc p := by
  have fork : inReplyRegion (BitVec.ofNat 64 0x4037a5) = true := by decide
  have noCh : inReplyRegion (BitVec.ofNat 64 0x403a61) = true := by decide
  have sysF : (0x4037a5 : Nat) ∉ Coverage.syscallRows.map Prod.fst := by decide
  have sysN : (0x403a61 : Nat) ∉ Coverage.syscallRows.map Prod.fst := by decide
  intro p mem
  simp only [postForkRow, postForkDead, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact never_child_src child
  all_goals first
    | exact never_wrong_src fork (by decide) sysF (by decide)
    | exact never_wrong_src noCh (by decide) sysN (by decide)

theorem holds_src (child : ParentSkipsChildArmAt) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : postForkRow.Holds h s :=
  Row.holds_regs_srcN postForkRow postForkRow_closed
    (fun _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q
      obtain ⟨b, hb, _⟩ := q
      simp [postForkRow] at hb)
    rfl (never_src child) inv src

end PostFork

open PostFork in
/-- Slice C on the source facts: from the fork call on, PID 1's saved launch calls are `read`,
`close`, `fork`, `wait4`, `kill` and `clock_nanosleep`. -/
theorem postForkNumbers_src (child : ParentSkipsChildArmAt) : PostForkNumbersAt := by
  intro h s w task entry nr inv src saved notPrep
  have mi := src.machine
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
  have since := holds_src child inv src _ (.inr ⟨task, entry, saved.found, carries, rfl⟩)
    ⟨p, mem, by change p.lo ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat; rw [rip]; exact lo,
      by change (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ p.hi; rw [rip]; exact hi,
      by rw [chain]; exact List.nil_prefix⟩
  obtain ⟨t, hT, hd⟩ := header_of_site saved.site off
  have anchors : ∀ p ∈ postForkRow.anchors,
      p.lo = p.hi ∧ ((p.lo = 0x400000 ∧ EntryFirstAt) ∨ p.lo ∈ headerNats) := fun p m =>
    ⟨(anchors_ok p m).1, (anchors_ok p m).2.imp_left fun e => ⟨e, entryFirst_src⟩⟩
  rcases launch_rip hT with l | f | n
  · exact notPrep (by
      unfold Prepare
      rw [hd]
      exact congrArg some (BitVec.eq_of_toNat_eq l))
  · exact header_of_since_src since src anchors rfl off hd (by rw [f]; decide +kernel)
      (by rw [f]; exact away_fork)
  · exact header_of_since_src since src anchors rfl off hd (by rw [n]; decide +kernel)
      (by rw [n]; exact away_noChild)

/-- Slice C on the source facts, with the child arm from `MTruncate.parentSkipsChildArm_src`. -/
theorem postForkNumbers_at : PostForkNumbersAt :=
  postForkNumbers_src MTruncate.parentSkipsChildArm_src

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
