import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostForkCalls
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueOutputRead
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainCollect
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ServingModel
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundaryFds
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArmWired
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Pid1Prov.PrepFork
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites.Launch

/-- At the pending fork, the successful preparation path reads a clear error byte at the CONFIG load. -/
def ClearSetupAtRead : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4036ab →
    Launch.StartingPost h → (s.regValue .r13).extractLsb' 0 8 = 0 → Pid1Prov.ActiveSetupPassed h

/-- The pending fork's phase follows from the preparation result at that earlier load. -/
theorem forkPhase_of_clearSetup (setup : ClearSetupAtRead) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ∃ i q keys j killAt replyAt, Active h i q ∧
      (monAt installed h).session.phase = .forking keys j killAt replyAt ∧ q.t.isSome = true ∧ q.child = none := by
  obtain ⟨front, read, tail, pre, spill, body, _, split, cut, on, pc, _, sel, ip, _, _, clear,
      starting, _, phase⟩ := Pid1Prov.forkMonitor_at_requestSpill_of_table inv src
        (Pid1Prov.preparationHistory_of_source inv src) pending nr
  obtain ⟨v, arch⟩ := inv.prefix front.length read (by simp [split])
  have atRead : Invariant installed front read.before v := by simpa [split] using arch
  have prior : Invariant installed (pre ++ spill :: body) read.before v := cut ▸ atRead
  obtain ⟨w', arch'⟩ := prior.prefix pre.length spill (by simp)
  have atSpill : Invariant installed pre spill.before w' := by simpa using arch'
  have value := ExecIsolation.ConfigWord.replyOffsetAtSpill_of_spill Pid1Prov.outputSpill atSpill sel ip
  obtain ⟨i, _, _, _, _, _, q, keys, k, r, act, recQ, ph, sample, child, _⟩ :=
    phase (setup atRead on pc starting clear) value
  exact ⟨i, q, keys, i, k, r, ⟨act, recQ⟩, ph, sample, child⟩

/-- PID 1 cannot leave a saved fork blocked or move off the processor before its reply. -/
private theorem pending_of_savedFork {h s w task entry} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 57) :
    ∃ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 57 := by
  have src := inv.sourceFacts
  have nr : Engine.syscallNumber entry.context = 57 := BitVec.toNat_inj.mp saved.number
  rcases saved.saved with phase | ⟨_, phase⟩
  · have current := PendingFork.fork_current inv src.machine src.prefixMachine task entry saved.found phase nr
    obtain ⟨call, pending, _, entryEq⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PendingFork
      ProvableZdr.Gate.Proof.PendingFork.pendingSyscall_of_lookup) current saved.found phase
    exact ⟨call, pending, entryEq ▸ nr⟩
  · exact (src.machine.pid1Ctx.blocked_number saved.found phase saved.number).elim

theorem forkSite_of_clearSetup (setup : ClearSetupAtRead) : ForkSite := by
  intro h s w task entry inv saved
  obtain ⟨_, pending, nr⟩ := pending_of_savedFork inv saved
  exact forkPhase_of_clearSetup setup inv inv.sourceFacts pending nr

set_option maxRecDepth 100000

open LinuxUser.Machine CallSetup Census Census.Prov Kept ChildAssembly ChildAssembly.PostFork

/-- The other five read callers are reachable only from boot or the frame-read header. -/
private def otherReads : Row where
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
private def otherCloses : Row where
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
private theorem otherReads_closed : otherReads.closed = true := by kept_closed otherReads

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem otherCloses_closed : otherCloses.closed = true := by kept_closed otherCloses

private def Misses (r : Row) (pc : Nat) : Prop :=
  ∀ p ∈ r.live ++ r.anchors, ¬ (p.lo ≤ pc ∧ pc ≤ p.hi)

private instance (r : Row) (pc : Nat) : Decidable (Misses r pc) := by unfold Misses; infer_instance

private theorem launch_callers {h s w task entry nr} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry nr) (pc : Nat) (good : List Nat) (r : Row)
    (holds : r.Holds h s) (returns : r.returns = [])
    (anch : ∀ p ∈ r.anchors, p.lo = p.hi ∧ (p.lo = 0x400000 ∨ p.lo ∈ headerNats))
    (first : ¬ Prepare h s ∨ Misses r 0x400eb5) (fork : Misses r 0x4037a5) (noChild : Misses r 0x403a61)
    (number : ∀ x ∈ Coverage.syscallRows, x.2 = nr → x.1 = pc)
    (reached : ReleasePC.reached pc = true) (notRoot : fnOf pc ∉ rootFns)
    (callers : successors.all (fun x => match x.2 with
      | .call target _ => target != fnOf pc || good.contains x.1 || covers r.live pc [x.1]
      | _ => true) = true) :
    ∃ caller ∈ good, [caller] <+: callSites h := by
  have src := inv.sourceFacts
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
    have anchors : ∀ p ∈ r.anchors, p.lo = p.hi ∧ ((p.lo = 0x400000 ∧ EntryFirst) ∨ p.lo ∈ headerNats) :=
      fun p m => ⟨(anch p m).1, (anch p m).2.imp_left fun eq => ⟨eq, entryFirst⟩⟩
    exfalso
    apply header_of_since since anchors returns off hd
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

/-- Every saved launch read has the marker caller or one of the two output callers. -/
theorem launchReadCallers {h s w task entry} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 0) :
    ∃ caller ∈ [0x4038d7, 0x403954, 0x405781], [caller] <+: callSites h := by
  apply launch_callers inv saved 0x4000ce _ otherReads
    (Row.holds_regs otherReads otherReads_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv)
    rfl (by decide +kernel) (.inr (by decide +kernel)) <;> decide +kernel

/-- After preparation, only the three parent close calls and the cleanup loop can issue a close. -/
theorem postForkCloseCallers {h s w task entry} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 3) (post : ¬ Prepare h s) :
    ∃ caller ∈ [0x4037d9, 0x4037fd, 0x403821, 0x4004c7], [caller] <+: callSites h := by
  apply launch_callers inv saved 0x400232 _ otherCloses
    (Row.holds_regs otherCloses otherCloses_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv)
    rfl (by decide +kernel) (.inl post) <;> decide +kernel


private theorem descriptorFrame : Pid1OpenSites.Pid1FdsFrame := fun inv mi =>
  KernelFrame.pid1Fds_frame_at inv mi (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)

/-- The saved read denotes a pipe, including when the descriptor is retained by a blocked wait. -/
theorem launchReadPipe {h s w task entry} (inv : Invariant installed h s w) (saved : SavedCall h s task entry 0) :
    ∃ file id, savedFile s task entry = some file ∧ file.target = .pipe id := by
  have src := inv.sourceFacts
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := fun cut => parts_of_src (src_prefix src cut)
  have bss : Pid1FdSources.BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have marker : HandlerWalks.ReaderAtPrefix h 0x4038b9 0x451090 := fun cut prior sel pc =>
    Pid1FdSources.markerReader_at_load descriptorFrame bss prior (src_prefix src cut) sel pc
  have output : HandlerWalks.ReaderAtPrefix h 0x403910 0x451088 := fun cut prior sel pc =>
    Pid1FdSources.outputReader_at_load descriptorFrame bss prior (src_prefix src cut) sel pc
  have site := launchReadCallers inv saved
  rcases saved.saved with ph | ⟨wait, ph⟩
  · have carries : Coverage.Carries task.phase entry := .inl ph
    obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine saved.found carries
    have rip : (Pid1Prov.savedIssueContext entry).RIP = ip := by
      change entry.returnPoint.rip - 2 = ip
      rw [ret]
      exact BitVec.add_sub_cancel ip 2
    have number : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide
    obtain ⟨file, id, fd, target⟩ := HandlerWalks.armRead_descriptor_of_prefixLookups descriptorFrame marker output inv
      parts past (ctx := Pid1Prov.savedIssueContext entry) (.inr ⟨_, _, saved.found, carries, rfl⟩)
      (by rw [rip]; exact number _ regs.row saved.number) site
    exact ⟨file, id, by simp only [savedFile, ph]; exact fd, target⟩
  · obtain ⟨ofd, pipe⟩ := HandlerWalks.armWait descriptorFrame marker output inv past site saved.found ph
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

open Pid1OpenSites Pid1FdSources ChildAssembly.LaunchActiveProof

private theorem noModel_of_suffix {h s w pre e rest} (inv : Invariant installed h s w)
    (cut : h = pre ++ e :: rest) (initial : ¬ModelOpen.SlotModel (pid1FdLedger pre))
    (noOpen : ∀ x ∈ e :: rest, ¬ModelOpen.ModelOpenTwo x) : ¬ModelOpen.SlotModel (pid1FdLedger h) := by
  have advance {p x tail} (atX : h = p ++ x :: tail) (old : ¬ModelOpen.SlotModel (pid1FdLedger p))
      (away : ¬ModelOpen.ModelOpenTwo x) : ¬ModelOpen.SlotModel (pid1FdLedger (p ++ [x])) := by
    obtain ⟨_, prior⟩ := inv_at inv atX
    intro held
    exact away ((ModelOpen.slotModel_step descriptorFrame prior (src_prefix inv.sourceFacts atX)
      (step_at inv atX) held).resolve_left old)
  apply after_anchor (C := fun g _ => ¬ModelOpen.SlotModel (pid1FdLedger g)) inv cut
    (advance cut initial (noOpen e List.mem_cons_self))
  intro p x tail split old
  exact advance (tail := tail) (by simp [cut, split]) old (noOpen x (by simp [split]))

private theorem noOpen_selected {e : Edge} (sel : Control.selected e.before) : ¬ModelOpen.ModelOpenTwo e := by
  rintro ⟨c, seen, pid, _⟩
  obtain ⟨task, entry, found, phase, _, _⟩ := Proof.pid1_call_entry seen pid
  obtain ⟨_, user⟩ := sel
  rw [found] at user
  rcases phase with ph | ⟨_, ph⟩ <;> simp [ph, Task.Phase.isUser] at user

/-- The last launch header traces back to the sampled clock. In between, and after the header,
PID 1 cannot reopen the model file on descriptor 2. -/
private theorem noModel_post {h s w task entry nr} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry nr) (post : ¬ Prepare h s) : ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have off : (enterSite s).isSome = false := by
    unfold enterSite
    rcases saved.saved with ph | ⟨_, ph⟩ <;> simp [saved.found, ph, Task.Phase.isUser]
  have offN : enterSite s = none := by cases x : enterSite s <;> simp_all
  obtain ⟨pre, e, tail, rfl, header, rest⟩ := last_header saved.site off
  have hd := (after_last (hA := pre) header rest offN).2
  have later : e.before.RIP ≠ 0x400eb5 := fun eq => post (by unfold Prepare; rw [hd, eq])
  obtain ⟨v, prior⟩ := inv_at inv (pre := pre) (x := e) (tail := tail) rfl
  have sel := PostFork.selected_of_enterSite (u := e.before) (by rw [header]; rfl)
  have atHeader : ∃ p ∈ clockRow.live, onSpan pre (ThreadContext.capture e.before) p := by
    rcases launch_rip header with setup | fork | cleanup
    · exact (later (BitVec.eq_of_toNat_eq setup)).elim
    · exact ⟨_, List.mem_cons_self, by change 0x4036e0 ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x4037ad; omega, List.nil_prefix⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by change 0x403a61 ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x403a61; omega, List.nil_prefix⟩
  obtain ⟨front, clock, _, walk, _, split, clockInv, _, clockSel, anchor, _, _, stay, _⟩ :=
    clock_holds prior _ (here_capture sel) atHeader
  obtain ⟨keys, i, phase, _⟩ := (Pid1Prov.prepClockEntry_of_source clockInv clockInv.sourceFacts
    clockSel (anchor_rip anchor)).starting
  have initial := ModelOpen.loaded_no_model descriptorFrame clockInv clockInv.sourceFacts (by
    change Files.Stage.of (ProvableZdr.Gate.Contracts.Reply.cls (monAt installed front).session.phase) = .loaded
    rw [phase]; rfl)
  have atCut : ¬ModelOpen.SlotModel (pid1FdLedger pre) := by
    apply noModel_of_suffix prior split initial
    intro x member
    rcases List.mem_cons.mp member with rfl | inside
    · exact noOpen_selected clockSel
    obtain ⟨p, more, eq⟩ := List.append_of_mem inside
    have atX : pre = (front ++ clock :: p) ++ x :: more := by simp [split, eq]
    obtain ⟨_, prev⟩ := inv_at prior atX
    rintro ⟨c, seen, who, nr, _⟩
    obtain ⟨_, en, _, _, _, here, row⟩ := saved_site prev seen who
    have reach := syscall_reached _ row
    obtain ⟨sp, member, onSp⟩ := stay p x more eq _ here reach
    have outside : ∀ z ∈ Coverage.syscallRows, z.2 = 2 →
        (clockRow.live ++ clockRow.anchors).all (fun span => !span.has z.1) = true := by decide +kernel
    have excluded := List.all_eq_true.mp (outside _ row nr) sp member
    simp only [has_of_on onSp, Bool.not_true] at excluded
    contradiction
  apply noModel_of_suffix inv (pre := pre) (e := e) (rest := tail) rfl atCut
  intro x member
  rcases List.mem_cons.mp member with rfl | inside
  · exact noOpen_selected sel
  obtain ⟨p, more, eq⟩ := List.append_of_mem inside
  have atX : pre ++ e :: tail = (pre ++ e :: p) ++ x :: more := by simp [eq]
  obtain ⟨_, prev⟩ := inv_at inv atX
  rintro ⟨c, seen, who, nr, _⟩
  obtain ⟨t, en, found, saved', number, _, _⟩ := saved_site prev seen who
  have earlier : ∀ y ∈ p, enterSite y.before = none := fun y m => rest y (eq ▸ List.mem_append_left _ m)
  have ⟨site, hd'⟩ := after_last (hA := pre) header earlier (rest x (eq ▸ List.mem_append_right _ List.mem_cons_self))
  have call : SavedCall (pre ++ e :: p) x.before t en 2 := ⟨site, found, saved', number.trans nr⟩
  exact absurd (postForkNumbers_wired prev call (fun prep => later (Option.some.inj (hd'.symm.trans prep)))) (by decide)

private theorem pipe_above_two {h s w file} {n : Nat} (inv : Invariant installed h s w)
    (low : 2 ≤ n) (noModel : ¬ModelOpen.SlotModel (pid1FdLedger h))
    (fd : descriptorFile? s pid1 n = some file) : ∃ id, file.target = .pipe id := by
  have src := inv.sourceFacts
  have agree := agreesAt descriptorFrame inv src
  obtain ⟨_, _, two, three, four, five, six, seven, high⟩ := src.machine.fds.1
  by_cases last : 8 ≤ n
  · have empty := high n last
    rw [fd] at empty
    contradiction
  have handle (slot : Pid1PipeSlot s n) : ∃ id, file.target = .pipe id := by
    rcases slot with empty | ⟨f, got, id, tgt⟩
    · simp [fd] at empty
    · cases Option.some.inj (fd.symm.trans got)
      exact ⟨id, tgt⟩
  have mem : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases two with empty | ⟨f, got, model | pipe⟩
    · simp [fd] at empty
    · cases Option.some.inj (fd.symm.trans got)
      cases lg : pid1FdLedger h 2 with
      | none =>
        have vacant := descriptor_none_of_free (agree.free 2 lg)
        rw [fd] at vacant
        contradiction
      | some g =>
        obtain ⟨actual, lookup, _, target⟩ := agree.held 2 g lg
        cases Option.some.inj (fd.symm.trans lookup)
        exact (noModel ⟨g, lg, (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
          ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.old_model) target model⟩).elim
    · cases Option.some.inj (fd.symm.trans got)
      exact pipe
  all_goals apply handle <;> assumption

/-- After the fork, every descriptor PID 1 successfully resolves for close is a pipe end. -/
theorem parentCloseSite : ParentCloseSite := by
  intro h s w task en inv saved post file lookup
  have src := inv.sourceFacts
  rcases saved.saved with ph | ⟨_, ph⟩
  · have carries : Coverage.Carries task.phase en := .inl ph
    obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine saved.found carries
    let ctx := Pid1Prov.savedIssueContext en
    have rip : ctx.RIP = ip := by
      change en.returnPoint.rip - 2 = ip
      rw [ret]; exact BitVec.add_sub_cancel ip 2
    have number : ∀ z ∈ Coverage.syscallRows, z.2 = 3 → z.1 = 0x400232 := by decide
    have pc : ctx.RIP.toNat = 0x400232 := by rw [rip]; exact number _ regs.row saved.number
    have here : Here s ctx := .inr ⟨_, _, saved.found, carries, rfl⟩
    obtain ⟨caller, mem, chain⟩ := postForkCloseCallers inv saved post
    have covered : ∀ c ∈ [0x4037d9,0x4037fd,0x403821,0x4004c7], covers MTruncate.armPath.live 0x400232 [c] = true := by decide +kernel
    obtain ⟨p, m, lo, hi, chainAt⟩ := covers_sound (covered _ mem) chain
    have active := activated_on_arm inv src here ⟨p, m, pc ▸ lo, pc ▸ hi, chainAt⟩
    have word : ∃ c : WordClose, c.caller = caller := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨.inputRead, rfl⟩
      · exact ⟨.outputWrite, rfl⟩
      · exact ⟨.markerWrite, rfl⟩
      · exact ⟨.requestLoop, rfl⟩
    obtain ⟨c, rfl⟩ := word
    have bound := word_close_bound descriptorFrame (SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill)
      c inv src active here pc chain
    apply pipe_above_two inv bound (noModel_post inv saved post)
    simp only [savedFile, ph] at lookup
    exact lookup
  · exact ((fdCallsAt inv src).notBlocked _ _ _ saved.found ph (by rw [saved.number]; decide)).elim

open X86 X86Proofs

private def fixedReadCountRow (marker : Bool) : Row where
  anchors := [Span.at (if marker then 0x4038cc else 0x403949)]
  live := if marker then [⟨0x4038d1,0x4038d7,[]⟩,⟨0x4000c0,0x4000ce,[0x4038d7]⟩]
          else [⟨0x40394e,0x403954,[]⟩,⟨0x4000c0,0x4000ce,[0x403954]⟩]
  regs := [.rdx]

private theorem fixedCountClosed (m : Bool) : (fixedReadCountRow m).closed = true := by
  cases m <;> kept_closed fixedReadCountRow

private def boundedR13 : Row where
  anchors := [Span.at 0x405774]
  live := [⟨0x405778,0x4057c9,[]⟩,⟨0x4000c0,0x4000d0,[0x405781]⟩]
  regs := [.r13]

private def boundedCount : Row where
  anchors := [Span.at 0x40577e]
  live := [Span.at 0x405781,⟨0x4000c0,0x4000ce,[0x405781]⟩]
  regs := [.rdx,.r13]

private theorem r13Closed : boundedR13.closed = true := by kept_closed boundedR13
private theorem boundedClosed : boundedCount.closed = true := by kept_closed boundedCount

private theorem savedReadPC {h s w task en} (inv : Invariant installed h s w) (saved : SavedCall h s task en 0) :
    Here s (Pid1Prov.savedIssueContext en) ∧ (Pid1Prov.savedIssueContext en).RIP.toNat = 0x4000ce := by
  have carries : Coverage.Carries task.phase en := saved.saved.imp_right Or.inl
  obtain ⟨ip, ret, regs, _⟩ := Pid1Stack.measured_of_carries inv.sourceFacts.machine saved.found carries
  refine ⟨.inr ⟨_, _, saved.found, carries, rfl⟩, ?_⟩
  have rip : (Pid1Prov.savedIssueContext en).RIP = ip := by
    change en.returnPoint.rip - 2 = ip
    rw [ret]; exact BitVec.add_sub_cancel ip 2
  have number : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide
  rw [rip]
  exact number _ regs.row saved.number

private theorem countAt {h s w ctx} {r : Row} {a caller : Nat} (inv : Invariant installed h s w)
    (closed : r.closed = true) (anchor : r.anchors = [Span.at a]) (ret : r.returns = [])
    (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = []) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x4000ce) (top : [caller] <+: callSites h) (mem : covers r.live 0x4000ce [caller] = true) :
    ∃ (pre : List Edge) (e : Edge) (v : Cursor) (i : StepInputs), Invariant installed pre e.before v ∧ Control.selected e.before ∧ e.before.RIP.toNat = a ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧ ∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg := by
  obtain ⟨p, m, lo, hi, stack⟩ := covers_sound mem top
  obtain ⟨pre,e,v,_,i,cut,prior,dec,on,base,regs,_⟩ := Row.holds_regs r closed (by rw [plain.1]; intro _ m; cases m)
    plain.2.1 (by rw [plain.2.2]; intro _ m; cases m) inv ctx here ⟨p,m,pc ▸ lo,pc ▸ hi,stack⟩
  rcases base with ⟨_, p, member, lo, hi, _⟩ | ⟨p, member, _⟩
  · rw [anchor, List.mem_singleton] at member
    subst p
    exact ⟨pre,e,v,i,prior,on,Nat.le_antisymm hi lo, dec ▸ (last_segment (e := e) (cut ▸ inv.reached)).1,regs⟩
  · rw [ret] at member
    cases member

/-- The marker read requests one byte and the discard caller requests one kibibyte. -/
theorem savedFixedReadCount {h s w task en} (marker : Bool) (inv : Invariant installed h s w)
    (saved : SavedCall h s task en 0) (top : [if marker then 0x4038d7 else 0x403954] <+: callSites h) :
    (Engine.syscallArguments en.context).arg3 = if marker then 1 else 1024 := by
  obtain ⟨here, pc⟩ := savedReadPC inv saved
  obtain ⟨_, e, _, _, prior, on, ip, run, regs⟩ := countAt (r := fixedReadCountRow marker) inv
    (fixedCountClosed marker) rfl rfl ⟨rfl, rfl, rfl⟩ here pc top (by cases marker <;> decide +kernel)
  change (Pid1Prov.savedIssueContext en).get .rdx = _
  rw [regs .rdx (by exact List.mem_cons_self)]
  cases marker with
  | false => exact (F4011a0P10.row403949.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) run).1.writes
  | true => exact (F4011a0P10.row4038cc.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) run).1.writes

local syntax "unfoldOutputState" (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfoldOutputState $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueOutputRead
      `ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.stateAt)) $[$loc]?)

private theorem selectedCount {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x405774) (run : Engine.step P s (.run i) = .next u es) : u.regValue .r13 ≠ 0 := by
  let src := inv.sourceFacts
  have source : KfSigkill.CryptoParts h s := ⟨Kept.parts_of_src src, fun cut => Kept.parts_of_src (src_prefix src cut), src.extra.transfers⟩
  have old := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueOutputRead
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue.selection) inv source on pc
  unfoldOutputState at old
  simp only [show (ThreadContext.capture s).RIP.toNat = 0x405774 from pc] at old
  obtain ⟨n, cf, _, ax⟩ := old
  change s.regValue .r13 = -(s.regValue .rsi + 0xffffffffffffc9e8) at n
  change (StatusFlags.ofRFLAGS s.RFLAGS).CF = decide ((s.regValue .rsi).toNat < 0x3618) at cf
  change s.regValue .rax = 1024 at ax
  have eff := (F4011a0P18.row405774.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) run).1
  have mov : u.regValue .r13 = if !(StatusFlags.ofRFLAGS s.RFLAGS).CF then s.regValue .rax else s.regValue .r13 := eff.writes
  rw [mov, cf, ax, n]
  by_cases small : (s.regValue .rsi).toNat < 0x3618
  · simp only [small, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    bv_omega
  · simp [small]

/-- Every saved read on the launch path requests a positive byte count. -/
theorem savedLaunchReadNonzero {h s w task en} (inv : Invariant installed h s w) (saved : SavedCall h s task en 0) :
    (Engine.syscallArguments en.context).arg3 ≠ 0 := by
  obtain ⟨caller, m, top⟩ := launchReadCallers inv saved
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · rw [savedFixedReadCount true inv saved top]; decide
  · rw [savedFixedReadCount false inv saved top]; decide
  obtain ⟨here, pc⟩ := savedReadPC inv saved
  obtain ⟨_, e, _, _, prior, on, ip, run, regs⟩ := countAt inv boundedClosed rfl rfl ⟨rfl, rfl, rfl⟩ here pc top (by decide +kernel)
  have eff := (F4011a0P18.row40577e.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) run).1
  have val : e.after.regValue .rdx = e.before.regValue .r13 := eff.writes
  have kept : e.after.regValue .r13 = e.before.regValue .r13 := eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  change (Pid1Prov.savedIssueContext en).get .rdx ≠ 0
  rw [regs .rdx (by decide), val, ← kept, ← regs .r13 (by decide)]
  obtain ⟨_, _, _, _, before, active, selectPC, selected, count⟩ := countAt inv r13Closed rfl rfl ⟨rfl, rfl, rfl⟩ here pc top (by decide +kernel)
  rw [count .r13 (by decide)]
  exact selectedCount before active selectPC selected

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Kept Pid1OpenSites Pid1OpenSites.Launch Contracts

/-- Post-fork read, close, kill, sleep and wait edges leave the wire and NSM log quiet. -/
theorem postForkSilent {h s w d u es c j q} (inv : Invariant installed h s w)
    (site : siteAt h s = .launch ∧ ¬ Prepare h s) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (act : Active h j q) :
    Silent h ⟨s,d,u,es⟩ c j q := by
  let e := Edge.mk s d u es
  have src := inv.sourceFacts
  obtain ⟨t,en,saved,_,file⟩ := HandlerWalks.saved_of_call (e := e) site.1 seen who
  have number := ChildAssembly.postForkNumbers_wired inv saved site.2
  have pipes (num : c.nr ∈ [0,3]) (f : OpenFile) (got : e.callFile c = some f) : ∃ id, f.target = .pipe id := by
    rcases (by simpa using num : c.nr = 0 ∨ c.nr = 3) with rd | cl
    · obtain ⟨file',id,look,tar⟩ := launchReadPipe inv (rd ▸ saved)
      cases Option.some.inj (got.symm.trans (file.trans look))
      exact ⟨id,tar⟩
    · exact parentCloseSite inv (cl ▸ saved) site.2 f (file.symm.trans got)
  suffices quiet : es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from
    ⟨⟨seen,who,act⟩,quiet.1,quiet.2⟩
  rcases Attempt.call_cases seen with ⟨a,choice,_⟩ | ⟨a,choice⟩
  · change d = .reply a at choice
    subst d
    exact HandlerWalks.replyQuiet _ number a inv src.machine step seen who rfl pipes
  · have choice' : d = .resume pid1 a := choice.trans (congrArg (fun tid => Decision.resume tid a) who)
    have retry := HandlerWalks.retry_numbers (fun prior => prior.sourceFacts.machine) childStepHiddenParentFrame
      inv src.machine seen who number pid1 a choice'
    subst d
    obtain ⟨_,t',en',wait,found,phase,num,_,_⟩ := Attempt.call_resume rfl seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    suffices es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from ⟨by simp [this.1],this.2⟩
    rcases retry with read | waited | slept
    · have saved' : SavedCall h s t' en' 0 := ⟨site.1,found,.inr ⟨_,phase⟩,num.symm.trans read⟩
      have frame : Pid1FdsFrame := fun prior mi => KernelFrame.pid1Fds_frame_at prior mi
        (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior prior.sourceFacts.prefixMachine)
      have bss : Pid1FdSources.BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
      have marker : HandlerWalks.ReaderAtPrefix h 0x4038b9 0x451090 := fun cut before sel pc =>
        Pid1FdSources.markerReader_at_load frame bss before (src_prefix src cut) sel pc
      have output : HandlerWalks.ReaderAtPrefix h 0x403910 0x451088 := fun cut before sel pc =>
        Pid1FdSources.outputReader_at_load frame bss before (src_prefix src cut) sel pc
      obtain ⟨fd,held⟩ := HandlerWalks.armWait frame marker output inv
        (fun cut => Kept.parts_of_src (src_prefix src cut)) (launchReadCallers inv saved')
        found phase (BitVec.eq_of_toNat_eq saved'.number)
      rcases held with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        exact (HandlerWalks.pipe_retry_frame inv found phase rfl trivial (fun _ => rfl) step).imp_right And.left
    · obtain ⟨_,_,_,rfl⟩ := HandlerWalks.wait4_retry_reason (fun prior => prior.sourceFacts.machine)
        childStepHiddenParentFrame inv found phase (num.symm.trans waited)
      exact HandlerWalks.child_retry_quiet inv found phase step
    · obtain ⟨_,rfl⟩ := HandlerWalks.sleep_retry_reason (fun prior => prior.sourceFacts.machine)
        childStepHiddenParentFrame inv found phase (num.symm.trans slept)
      obtain ⟨_,ev,log,_⟩ := HandlerWalks.sleep_resume_frame inv src.machine found phase (num.symm.trans slept) step
      exact ⟨ev,log⟩

end ProvableZdr.Gate.Proof.Sub.PostForkRows
