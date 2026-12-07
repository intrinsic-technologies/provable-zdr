import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EntryFirstSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadFiles
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Census.Prov.Successors

/-! # The launch read callers and the read pipe on the source facts

Copy of `launch_callers`, `launchReadCallers`, `postForkCloseCallers` and `launchReadPipe`
(`Sites.lean`) with a `SourceFacts` argument in place of `inv.sourceFacts`:

* the rows hold by `Row.holds_regs_src`, and the entry anchor asks `ChildAssembly.EntryFirstAt`
  through `ChildAssembly.header_of_since_src`;
* the reader words come from `Pid1FdSources.markerReader_at_load_of_history` /
  `outputReader_at_load_of_history`, and the armed read from
  `HandlerWalks.armRead_descriptor_of_archivedLookups` / `HandlerWalks.armWait_of_history`, none of which
  takes the global descriptor frame.

So the module stays below `Machine/HistoryInduction`. -/

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites.Launch
open LinuxUser.Machine CallSetup Census Census.Prov Kept ChildAssembly ChildAssembly.PostFork

/-- The other five read callers are reachable only from boot or the frame-read header. -/
private def otherReadsS : Row where
  anchors := [⟨0x400000, 0x400000, []⟩, ⟨0x400b5d, 0x400b5d, []⟩]
  live := [
    ⟨0x400003, 0x40000a, []⟩, ⟨0x400560, 0x4005b4, []⟩, ⟨0x400980, 0x4009a4, []⟩,
    ⟨0x4009b5, 0x400ab7, []⟩, ⟨0x400b66, 0x400be6, []⟩, ⟨0x400bf1, 0x400c10, []⟩,
    ⟨0x400c1b, 0x400c23, []⟩, ⟨0x400c2e, 0x400c36, []⟩, ⟨0x400c41, 0x400c65, []⟩,
    ⟨0x400c6c, 0x400c74, []⟩, ⟨0x400c7b, 0x400c83, []⟩, ⟨0x400c8a, 0x400c92, []⟩,
    ⟨0x400c99, 0x400c9e, []⟩, ⟨0x400ca5, 0x400d0e, []⟩, ⟨0x4001c0, 0x4001dc, [0x400518, 0x400aa7]⟩,
    ⟨0x4001e0, 0x4001f5, [0x400542, 0x400aa7]⟩, ⟨0x400160, 0x400170, [0x40057f]⟩, ⟨0x4000c0, 0x4000d0, [0x4005ab]⟩,
    ⟨0x400370, 0x400388, [0x400990]⟩, ⟨0x4000c0, 0x4000d0, [0x4009e9]⟩, ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩,
    ⟨0x400220, 0x400234, [0x400a6c]⟩, ⟨0x4002e0, 0x400308, [0x400a7a]⟩, ⟨0x400390, 0x4003a8, [0x400a88]⟩,
    ⟨0x400510, 0x40055b, [0x400aa7]⟩, ⟨0x4000c0, 0x4000d0, [0x400b79]⟩, ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩]

/-- The eight other close callers are reachable from boot, preparation, or a non-launch header. -/
private def otherClosesS : Row where
  anchors := [⟨0x400000, 0x400000, []⟩, ⟨0x400083, 0x400083, []⟩, ⟨0x400d32, 0x400d32, []⟩, ⟨0x400da8, 0x400da8, []⟩, ⟨0x400e30, 0x400e30, []⟩, ⟨0x400e89, 0x400e89, []⟩, ⟨0x400eb5, 0x400eb5, []⟩, ⟨0x400fb8, 0x400fb8, []⟩, ⟨0x40398d, 0x40398d, []⟩]
  live := [
    ⟨0x400003, 0x40000a, []⟩, ⟨0x400014, 0x400020, []⟩, ⟨0x40008a, 0x40008a, []⟩,
    ⟨0x400560, 0x4005cb, []⟩, ⟨0x4005f0, 0x4008d6, []⟩, ⟨0x4008e6, 0x40090e, []⟩,
    ⟨0x400920, 0x4009a4, []⟩, ⟨0x4009b5, 0x400ab7, []⟩, ⟨0x400d39, 0x400d48, []⟩,
    ⟨0x400daf, 0x400dbe, []⟩, ⟨0x400e37, 0x400e45, []⟩, ⟨0x400e90, 0x400e9d, []⟩,
    ⟨0x400ebc, 0x400eca, []⟩, ⟨0x400fbf, 0x400fce, []⟩, ⟨0x4011a0, 0x4011c0, []⟩,
    ⟨0x4012ad, 0x4012b3, []⟩, ⟨0x40133a, 0x4013a2, []⟩, ⟨0x402bdf, 0x402d1b, []⟩,
    ⟨0x403111, 0x4032ad, []⟩, ⟨0x4032c7, 0x403409, []⟩, ⟨0x403994, 0x403a4d, []⟩,
    ⟨0x403a54, 0x403a5f, []⟩, ⟨0x4001c0, 0x4001dc, [0x400518, 0x400aa7]⟩, ⟨0x4001e0, 0x4001f5, [0x400542, 0x400aa7]⟩,
    ⟨0x400160, 0x400170, [0x40057f]⟩, ⟨0x4000c0, 0x4000d0, [0x4005ab]⟩, ⟨0x400220, 0x400232, [0x4005cb]⟩,
    ⟨0x400280, 0x400297, [0x400623]⟩, ⟨0x400260, 0x400272, [0x400643]⟩, ⟨0x400220, 0x400234, [0x4006a7]⟩,
    ⟨0x400220, 0x400234, [0x4006f7]⟩, ⟨0x4003d0, 0x4003e8, [0x4008c9]⟩, ⟨0x400220, 0x400232, [0x4008d6]⟩,
    ⟨0x4003d0, 0x4003e8, [0x400900]⟩, ⟨0x400330, 0x40034b, [0x400951]⟩, ⟨0x400370, 0x400388, [0x400990]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4009e9]⟩, ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩, ⟨0x400220, 0x400234, [0x400a6c]⟩,
    ⟨0x4002e0, 0x400308, [0x400a7a]⟩, ⟨0x400390, 0x4003a8, [0x400a88]⟩, ⟨0x400510, 0x40055b, [0x400aa7]⟩,
    ⟨0x4066d0, 0x406714, [0x402bfc]⟩, ⟨0x400100, 0x400117, [0x402c16]⟩, ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩, ⟨0x4066d0, 0x406714, [0x402c62]⟩, ⟨0x4066d0, 0x406714, [0x40313f]⟩,
    ⟨0x406720, 0x4067ef, [0x4031bd]⟩, ⟨0x400160, 0x400170, [0x4031e9]⟩, ⟨0x400220, 0x400232, [0x4032ad]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩, ⟨0x400220, 0x400232, [0x403409]⟩, ⟨0x400280, 0x400297, [0x40399c]⟩,
    ⟨0x400260, 0x400272, [0x4039c2]⟩, ⟨0x400220, 0x400234, [0x403a28]⟩, ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem otherReadsS_closed : otherReadsS.closed = true := by kept_closed otherReadsS

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem otherClosesS_closed : otherClosesS.closed = true := by kept_closed otherClosesS

private def MissesS (r : Row) (pc : Nat) : Prop :=
  ∀ p ∈ r.live ++ r.anchors, ¬ (p.lo ≤ pc ∧ pc ≤ p.hi)

private instance (r : Row) (pc : Nat) : Decidable (MissesS r pc) := by unfold MissesS; infer_instance

private theorem launch_callers_src {h s w task entry nr} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedCall h s task entry nr) (pc : Nat) (good : List Nat) (r : Row)
    (holds : r.Holds h s) (returns : r.returns = [])
    (anch : ∀ p ∈ r.anchors, p.lo = p.hi ∧ (p.lo = 0x400000 ∨ p.lo ∈ headerNats))
    (first : ¬ Prepare h s ∨ MissesS r 0x400eb5) (fork : MissesS r 0x4037a5) (noChild : MissesS r 0x403a61)
    (number : ∀ x ∈ Coverage.syscallRows, x.2 = nr → x.1 = pc)
    (reached : ReleasePC.reached pc = true) (notRoot : fnOf pc ∉ rootFns)
    (callers : successors.all (fun x => match x.2 with
      | .call target _ => target != fnOf pc || good.contains x.1 || covers r.live pc [x.1]
      | _ => true) = true) :
    ∃ caller ∈ good, [caller] <+: callSites h := by
  have carries : Coverage.Carries task.phase entry := saved.saved.imp_right Or.inl
  obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine saved.found carries
  have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, saved.found, carries, rfl⟩
  have rip : (Pid1Prov.savedIssueContext entry).RIP = ip := by
    change entry.returnPoint.rip - 2 = ip
    rw [ret]
    exact BitVec.add_sub_cancel ip 2
  have atPC : (Pid1Prov.savedIssueContext entry).RIP.toNat = pc := by
    rw [rip]; exact number _ regs.row saved.number
  have reach : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true := atPC ▸ reached
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := fun cut => parts_of_src (src_prefix src cut)
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv parts past).top _ here reach
    rw [stack, atPC] at top
    exact (notRoot top).elim
  | cons f tail =>
    have flow := top_frame_flow inv parts past here reach stack
    rw [atPC] at flow
    have top : [Pid1Stack.callPC f] <+: callSites h := by unfold callSites; rw [stack]; exact ⟨_, rfl⟩
    by_cases ok : Pid1Stack.callPC f ∈ good
    · exact ⟨_, ok, top⟩
    have live : covers r.live pc [Pid1Stack.callPC f] = true := by
      simpa [ok] using List.all_eq_true.mp callers _ flow
    obtain ⟨p, mem, lo, hi, chain⟩ := covers_sound live top
    have since := holds _ here ⟨p, mem, atPC ▸ lo, atPC ▸ hi, chain⟩
    have off : (enterSite s).isSome = false := by
      unfold enterSite
      rcases saved.saved with ph | ⟨_, ph⟩ <;> simp [saved.found, ph, Task.Phase.isUser]
    obtain ⟨t, hdr, hd⟩ := header_of_site saved.site off
    have anchors : ∀ p ∈ r.anchors, p.lo = p.hi ∧ ((p.lo = 0x400000 ∧ EntryFirstAt) ∨ p.lo ∈ headerNats) :=
      fun p m => ⟨(anch p m).1, (anch p m).2.imp_left fun eq => ⟨eq, entryFirst_src⟩⟩
    exfalso
    apply header_of_since_src since src anchors returns off hd
    · rcases launch_rip hdr with a | b | c
      · rw [a]; decide +kernel
      · rw [b]; decide +kernel
      · rw [c]; decide +kernel
    · rcases launch_rip hdr with prep | forked | failed
      · rcases first with post | away
        · exact (post (by unfold Prepare; rw [hd]; exact congrArg some (BitVec.eq_of_toNat_eq (y := 0x400eb5) prep))).elim
        · rwa [prep]
      · rwa [forked]
      · rwa [failed]

/-- `launchReadCallers` on the source facts: every saved launch read has the marker caller or one
of the two output callers. -/
theorem launchReadCallers_src {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedCall h s task entry 0) :
    ∃ caller ∈ [0x4038d7, 0x403954, 0x405781], [caller] <+: callSites h := by
  apply launch_callers_src inv src saved 0x4000ce _ otherReadsS
    (Row.holds_regs_src otherReadsS otherReadsS_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src)
    rfl (by decide +kernel) (.inr (by decide +kernel)) <;> decide +kernel

/-- `postForkCloseCallers` on the source facts: after preparation, only the three parent close
calls and the cleanup loop can issue a close. -/
theorem postForkCloseCallers_src {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedCall h s task entry 3) (post : ¬ Prepare h s) :
    ∃ caller ∈ [0x4037d9, 0x4037fd, 0x403821, 0x4004c7], [caller] <+: callSites h := by
  apply launch_callers_src inv src saved 0x400232 _ otherClosesS
    (Row.holds_regs_src otherClosesS otherClosesS_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src)
    rfl (by decide +kernel) (.inl post) <;> decide +kernel


/-- `launchReadPipe` on the source facts: the saved read denotes a pipe, including when the
descriptor is retained by a blocked wait. -/
theorem launchReadPipe_src {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedCall h s task entry 0) :
    ∃ file id, savedFile s task entry = some file ∧ file.target = .pipe id := by
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := fun cut => parts_of_src (src_prefix src cut)
  have bss : Pid1FdSources.BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have marker : HandlerWalks.ReaderAtPrefix h 0x4038b9 0x451090 := fun cut prior sel pc =>
    Pid1FdSources.markerReader_at_load_of_history bss prior (src_prefix src cut) sel pc
  have output : HandlerWalks.ReaderAtPrefix h 0x403910 0x451088 := fun cut prior sel pc =>
    Pid1FdSources.outputReader_at_load_of_history bss prior (src_prefix src cut) sel pc
  have site := launchReadCallers_src inv src saved
  rcases saved.saved with ph | ⟨wait, ph⟩
  · have carries : Coverage.Carries task.phase entry := .inl ph
    obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine saved.found carries
    have rip : (Pid1Prov.savedIssueContext entry).RIP = ip := by
      change entry.returnPoint.rip - 2 = ip
      rw [ret]
      exact BitVec.add_sub_cancel ip 2
    have number : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide
    obtain ⟨file, id, fd, target⟩ := HandlerWalks.armRead_descriptor_of_archivedLookups marker output inv
      parts past (ctx := Pid1Prov.savedIssueContext entry) (.inr ⟨_, _, saved.found, carries, rfl⟩)
      (by rw [rip]; exact number _ regs.row saved.number) site
    exact ⟨file, id, by simp only [savedFile, ph]; exact fd, target⟩
  · obtain ⟨ofd, pipe⟩ := HandlerWalks.armWait_of_history marker output inv past site saved.found ph
      (BitVec.eq_of_toNat_eq saved.number)
    obtain ⟨_, facts⟩ := src.machine.procs
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
      (pid1, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr saved.found)
    have valid : s.external.taskWaitValid wait = true := by
      simpa only [ph] using (Bool.and_eq_true_iff.mp row).2
    have reader : (s.external.openFiles.openFiles.get? ofd).any (fun f => f.target.testPipe matches .is _) = true := by
      rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact valid
      · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1
    cases lookup : s.external.openFiles.openFiles.get? ofd with
    | none => rw [lookup] at reader; contradiction
    | some file =>
      rw [lookup] at reader
      obtain ⟨id, target⟩ : ∃ id, file.target = .pipe id := by
        cases kind : file.target <;> simp [kind, OpenTarget.testPipe] at reader <;> exact ⟨_, rfl⟩
      refine ⟨file, id, ?_, target⟩
      rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simpa [savedFile, ph, Task.heldWait, Wait.references] using lookup

end ProvableZdr.Gate.Proof.Sub.PostForkRows
