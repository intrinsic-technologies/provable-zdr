import ProvableZdr.Gate.Proof.AttestRegion
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AcceptRow
import ProvableZdr.Gate.Proof.AttestIoctlCompletion
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestRetryLoop
import ProvableZdr.Gate.Contracts.Receive.AttestDrawCall
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected

/-! # ATTEST completion tails

Every edge between the loop-head MOV at 0x401450 and the getrandom completion
lies after the ATTEST session entry, so the region invariant (`AttestRegionInv`)
holds before it.  With no outstanding child PID 1 is the only task, hence each
edge is PID 1's turn at the ATTEST site and completes no call except the final
reply.  `quiet_interval_draws` then gives `DrawCompletionHead`. -/

set_option autoImplicit false

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge Contracts.Wire Contracts.Reply

/-! ## Site bookkeeping -/

theorem foldl_site_silent {g : List Edge} (silent : ∀ e ∈ g, enterSite e.before = none) (site : Site) :
    g.foldl (fun site e => (enterSite e.before).getD site) site = site := by
  induction g generalizing site with
  | nil => rfl
  | cons e g ih =>
    simp only [List.foldl_cons, silent e List.mem_cons_self, Option.getD_none]
    exact ih (fun x m => silent x (List.mem_cons_of_mem _ m)) site

theorem siteAt_after_entry {pre : List Edge} {first : Edge} {g : List Edge} {x : KernelState}
    (mark : enterSite first.before = some .attest)
    (silent : ∀ e ∈ g, enterSite e.before = none) (clear : enterSite x = none) :
    siteAt (pre ++ first :: g) x = .attest := by
  unfold siteAt
  rw [clear, Option.getD_none, List.foldl_append, List.foldl_cons, mark, Option.getD_some]
  exact foldl_site_silent silent _

/-! ## One edge inside the region -/

theorem only_pid1 {h s w} (inv : Invariant installed h s w) (noChild : outstandingChild h = none) :
    VM.OnlyTask s pid1 := by
  have domain := inv.endpoint.refined.lifetime.domain
  rw [noChild] at domain
  exact ProcessDomain.onlyTask domain

/-- Scheduling or resuming an absent task is rejected; run and reply consult
the current task. -/
theorem edge_actor_present {e : Edge} {tid : Tid} (who : e.actor = some tid)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    ∃ t, e.before.external.task? tid = some t := by
  cases row : e.before.external.task? tid with
  | some t => exact ⟨t,rfl⟩
  | none =>
    exfalso
    cases d : e.decision <;> rw [d] at actual <;> simp only [Edge.actor,d] at who
    case schedule t =>
      cases Option.some.inj who
      rw [VM.engine_schedule_absent row] at actual
      contradiction
    case resume t answers =>
      cases Option.some.inj who
      have free : ∀ t, e.before.external.task? tid = some t → ∀ ent wait, t.phase ≠ .blocked ent wait := by
        intro task found; rw [row] at found; contradiction
      rw [VM.engine_resume_notBlocked _ _ free] at actual
      contradiction
    case run inputs =>
      simp [Engine.step,who,KernelData.userExecution?,KernelData.taskAt?,row] at actual
    case reply answers =>
      simp [Engine.step,who,KernelData.pendingSyscall?,KernelData.taskAt?,row] at actual
    all_goals contradiction

theorem region_phase {base h s} (reg : Receive.AttestRegion base h s) :
    Solo pid1 s ∨ ∃ task entry, s.external.task? pid1 = some task ∧ task.phase = .syscall entry := by
  cases reg with
  | pending task entry found phase _ _ _ _ _ _ => exact .inr ⟨task, entry, found, phase⟩
  | proOp solo _ _ => exact .inl solo
  | proSwitch solo _ _ _ _ _ _ => exact .inl solo
  | sub solo _ _ _ _ _ _ => exact .inl solo
  | crypto solo _ _ _ _ _ _ _ _ => exact .inl solo
  | main solo _ => exact .inl solo
  | startExit solo _ => exact .inl solo
  | panic solo _ => exact .inl solo

theorem edge_actor_eq (x : Edge) : x.actor = actor x.before x.decision := by
  rcases x with ⟨s, d, u, es⟩
  cases d <;> rfl

/-- An edge inside the ATTEST region: PID 1's turn at the ATTEST site, and
call-free unless it replies to a pending call. -/
theorem region_edge_quiet {Q : List Edge} {x : Edge} {v base}
    (inv : Invariant installed Q x.before v) (reg : Receive.AttestRegionInv base Q x.before)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (site : siteAt Q x.before = .attest)
    (noReply : ∀ a, x.decision = .reply a → x.before.external.pendingSyscall? pid1 = none) :
    x.call = none ∧ engineTurn x.before x.decision = false ∧ gateSite Q x.before x.decision = .attest := by
  have only := only_pid1 inv reg.noChild
  have actorPid : ∀ tid, x.actor = some tid → tid = pid1 := fun tid who => by
    obtain ⟨t, found⟩ := edge_actor_present who step
    exact only tid t found
  refine ⟨?_, ?_, ?_⟩
  · rcases x with ⟨s, d, u, es⟩
    cases d with
    | reply a =>
      cases cur : s.external.current with
      | none => simp [Edge.call, cur]
      | some tid =>
        have same := actorPid tid (by simp [Edge.actor, cur])
        subst same
        simp [Edge.call, cur, noReply a rfl]
    | resume tid a =>
      have same := actorPid tid rfl
      subst same
      cases found : s.external.task? pid1 with
      | none => simp [Edge.call, found]
      | some t =>
        have notBlocked : ∀ en wt, t.phase ≠ .blocked en wt := by
          intro en wt hb
          rcases region_phase reg.region with solo | ⟨task, entry, f2, ph⟩
          · obtain ⟨t', f', u'⟩ := solo.user
            change s.external.task? pid1 = some t' at f'
            rw [found] at f'; cases f'; rw [u'] at hb; cases hb
          · change s.external.task? pid1 = some task at f2
            rw [found] at f2; cases f2; rw [ph] at hb; cases hb
        cases ph : t.phase with
        | blocked en wt => exact (notBlocked en wt ph).elim
        | _ => simp [Edge.call, found, ph]
    | _ => simp [Edge.call]
  · unfold engineTurn
    cases a : actor x.before x.decision with
    | none => rfl
    | some tid =>
      have same := actorPid tid ((edge_actor_eq x).trans a)
      subst same
      simp
  · unfold gateSite
    cases a : actor x.before x.decision with
    | none => exact site
    | some tid =>
      have same := actorPid tid ((edge_actor_eq x).trans a)
      subst same
      simpa using site

/-! ## The getrandom completion interval -/

private def headCallPath : InstructionPath :=
  ⟨fun j => ([0x401450,0x401453] : List (BitVec 64)).getD j 0,1⟩

theorem parentInstruction_of_run {e : Edge} {i} (choice : e.decision = .run i) (sel : Control.selected e.before) :
    parentInstruction e = some e.before.RIP := by
  obtain ⟨cur, user⟩ := sel
  rcases e with ⟨s, d, u, es⟩
  change d = .run i at choice
  subst choice
  simp only at cur user
  simp [parentInstruction, cur, user]

theorem pending_none_of_scrub {s : KernelState} {ctx} (scrub : Control.scrubContext s = some ctx) :
    s.external.pendingSyscall? pid1 = none := by
  cases hp : s.external.pendingSyscall? pid1 with
  | none => rfl
  | some p =>
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
    simp [Control.scrubContext, found, phase] at scrub

theorem enterSite_none_of_saved {s : KernelState} {entry} (saved : SavedEntry s entry) :
    enterSite s = none := by
  obtain ⟨task, found, ph | ⟨_, ph⟩⟩ := saved <;>
    simp [enterSite, found, ph, Task.Phase.isUser]

/-- A list split around `first` and around a block `M` that cannot contain
`first`: `M` lies inside the part after `first`. -/
theorem suffix_after_first {pre tail P M : List Edge} {first : Edge}
    (eq : pre ++ first :: tail = P ++ M) (notFirst : first ∉ M) :
    ∃ g, tail = g ++ M ∧ P = pre ++ first :: g := by
  rcases List.append_eq_append_iff.mp eq with ⟨a, hP, hrest⟩ | ⟨c, hpre, hM⟩
  · cases a with
    | nil =>
      simp only [List.nil_append] at hrest
      exact (notFirst (hrest ▸ List.mem_cons_self)).elim
    | cons y g =>
      obtain ⟨rfl, ht⟩ := List.cons.inj hrest
      exact ⟨g, ht, hP⟩
  · exact (notFirst (hM ▸ List.mem_append_right _ List.mem_cons_self)).elim

/-- The interval begins with the actual loop-head instruction and contains no
later execution of that instruction before the getrandom completion. -/
def LastDrawCompletionHead : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 318 →
    ∃ pre mov rest v, h = pre ++ mov :: rest ∧ Invariant installed pre mov.before v ∧
      parentInstruction mov = some 0x401450 ∧
      (∀ x ∈ rest, parentInstruction x ≠ some 0x401450) ∧
      (∀ x ∈ mov :: rest, Receive.AttestDrawEdge x) ∧ (rxAt installed (mov :: rest)).draws = []

/-- Every getrandom completion at the ATTEST site follows the MOV at the loop
head 0x401450; the edges in between are draw edges completing no draw. -/
theorem last_draw_completion_head
    (coverage : GateTransferCoverage)
    (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue) (census : AttestSiteSteps MachineInv) :
    LastDrawCompletionHead := by
  intro h s w d u es c edge nr
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers, rfl⟩, _⟩ :=
    Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call pid nr
  obtain ⟨p, pending, num, _, _⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num
  rw [pid]
  intro p pending num
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
  have nr318 : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  have saved : SavedEntry s p.entry := ⟨p.task, found, .inl phase⟩
  have clear : enterSite s = none := enterSite_none_of_saved saved
  have hidden : Control.scrubContext s = none := by simp [Control.scrubContext, found, phase]
  have site : siteAt h s = .attest := gateSite_parent_of_ne_launch edge.site (by decide)
  obtain ⟨pre, first, tail, cursor, split1, _, mark, silent, pFirst, startInv⟩ :=
    Receive.attest_region_start coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine edge.inv site clear hidden
  -- the saved interval of the pending getrandom
  obtain ⟨pre0, issue, delay, span⟩ := entry_interval edge.inv.reached saved
  obtain ⟨pc, record, ret⟩ := issued edge.inv span
  have measured : Coverage.MeasuredEntry p.entry := by
    first | exact edge.machine.pid1Ctx.pending found phase
          | simpa only [phase] using edge.machine.pid1Ctx p.task found
  have atPC : pc = 0x400155 := by
    have back := attest_return_pc (nr := 318) measured (by rw [nr318]; rfl) (by simp)
    have sub := congrArg (fun q : BitVec 64 => q - 2) (ret.symm.trans back)
    simp only [BitVec.add_sub_cancel] at sub
    exact sub.trans (by decide)
  subst atPC
  obtain ⟨v0, snapshot⟩ := edge.inv.prefix pre0.length issue (by simp [span.split])
  have source0 : Invariant installed pre0 issue.before v0 := by simpa [span.split] using snapshot
  have origin := measured_wrapper_issue_prefix getrandomPrelude (by simp [measuredPreludes]) coverage
    (measured_wrapper_entry_push coverage machine (by decide)) source0 record
  cases origin with
  | @push A cs ci cu body cc j split0 sourceA active ordinary direct target trace visible _ _ ranI _ _ =>
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
  have listed := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1)
    (by decide) (by decide) target
  have csPC : cs.RIP = 0x401453 :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (wrapper_issue_callers.2.1 ▸ listed))
  -- the MOV at the loop head
  have incoming : NoExceptionalIncoming headCallPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage
  obtain ⟨P, mov, idle, vm, i, splitA, sourceM, choiceM, selM, ripM, _, idleAll, _⟩ :=
    NoExceptionalIncoming.last_step incoming sourceA ⟨0,by decide⟩ ⟨_,Control.activeContext active.1 active.2,csPC⟩
      (by decide) (by decide)
  let push : Edge := ⟨cs,.run ci,cu,[]⟩
  let M : List Edge := mov :: idle ++ push :: body ++ issue :: delay
  have splitM : h = P ++ M := by
    simp [M, push, span.split, split0, splitA, List.append_assoc]
  have ripM' : mov.before.RIP = 0x401450 := ripM
  have bodySites : ∀ x ∈ body, parentInstruction x ≠ some 0x400d32 := by
    intro x mem hx
    have inSites : (0x400d32 : BitVec 64) ∈ getrandomPrelude.sites := by
      rw [← trace]; exact List.mem_filterMap.mpr ⟨x, mem, hx⟩
    revert inSites; decide
  have pushPI : parentInstruction push = some 0x401453 := by
    rw [parentInstruction_of_run (e := push) rfl active]; exact congrArg some csPC
  have notFirst : first ∉ M := by
    intro mem
    simp only [M, List.mem_append, List.mem_cons, or_assoc] at mem
    rcases mem with rfl | mem | rfl | mem | rfl | mem
    · rw [parentInstruction_of_run choiceM selM, ripM'] at pFirst; exact absurd pFirst (by decide)
    · rw [(idleAll _ mem).1] at pFirst; cases pFirst
    · rw [pushPI] at pFirst; exact absurd pFirst (by decide)
    · exact bodySites _ mem pFirst
    · rw [record] at pFirst; exact absurd pFirst (by decide)
    · rw [enterSite_none_of_saved (span.continuous _ mem).1] at mark; cases mark
  obtain ⟨g, tailEq, PEq⟩ := suffix_after_first (split1.symm.trans splitM) notFirst
  have quiet : ∀ g2 x rest2, M = g2 ++ x :: rest2 → x.call = none ∧
      (NetworkDecision x.decision = false →
        engineTurn x.before x.decision = false ∧ gateSite (P ++ g2) x.before x.decision = .attest) := by
    intro g2 x rest2 hM
    have xM : x ∈ M := by rw [hM]; simp
    have tailSplit : tail = (g ++ g2) ++ x :: rest2 := by rw [tailEq, hM]; simp
    have hfull : Invariant installed (pre ++ first :: ((g ++ g2) ++ x :: rest2)) s w := by
      rw [← tailSplit, ← split1]; exact edge.inv
    have silent' : ∀ e ∈ (g ++ g2) ++ x :: rest2, enterSite e.before = none := by
      rw [← tailSplit]; exact silent
    have reg := Receive.attest_region_prefix coverage onlyStart replyFrame resumeFrame liveFrames
      retAligned visibleKept machine hfull silent' startInv
    have Qeq : pre ++ first :: (g ++ g2) = P ++ g2 := by rw [PEq]; simp
    rw [Qeq] at reg
    have hsplit : h = (P ++ g2) ++ x :: rest2 := by rw [splitM, hM]; simp
    have pos : h[(P ++ g2).length]? = some x := by rw [hsplit]; simp
    obtain ⟨v, snap⟩ := edge.inv.prefix _ x pos
    have take : h.take (P ++ g2).length = P ++ g2 := by rw [hsplit, List.take_left]
    rw [take] at snap
    have step := (last_segment (e := x) (pre := P ++ g2) (post := rest2) (hsplit ▸ edge.inv.reached)).1
    have siteX : siteAt (P ++ g2) x.before = .attest := by
      rw [← Qeq]
      exact siteAt_after_entry mark (fun e m => silent' e (List.mem_append_left _ m))
        (silent' x (List.mem_append_right _ List.mem_cons_self))
    have noReply : ∀ a, x.decision = .reply a → x.before.external.pendingSyscall? pid1 = none := by
      intro a dx
      simp only [M, List.mem_append, List.mem_cons, or_assoc] at xM
      rcases xM with rfl | mem | rfl | mem | rfl | mem
      · exact pending_none_of_scrub (Control.activeContext selM.1 selM.2)
      · obtain ⟨ctx, sc, _⟩ := (idleAll _ mem).2.1
        exact pending_none_of_scrub sc
      · exact pending_none_of_scrub (Control.activeContext active.1 active.2)
      · obtain ⟨_, ctx, sc, _⟩ := visible _ mem
        exact pending_none_of_scrub sc
      · rw [ranI] at dx; cases dx
      · cases hq : x.before.external.pendingSyscall? pid1 with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨fq, phq, _⟩ := Contracts.Attempt.ref_task q
          obtain ⟨⟨t1, f1, ph1⟩, ⟨t2, f2, ph2⟩⟩ := span.continuous x mem
          rw [fq] at f1
          cases f1
          have same : q.entry = p.entry := by
            rcases ph1 with ph1 | ⟨_, ph1⟩
            · rw [phq] at ph1; exact Task.Phase.syscall.inj ph1
            · rw [phq] at ph1; cases ph1
          rw [dx] at step
          have sel := (Receive.attest_draw_resume snap q hq (same ▸ nr318) step).1
          have user := sel.2
          rcases ph2 with ph2 | ⟨_, ph2⟩ <;> simp [f2, ph2, Task.Phase.isUser] at user
    obtain ⟨call, turn, gs⟩ := region_edge_quiet snap reg step siteX noReply
    exact ⟨call, fun _ => ⟨turn, gs⟩⟩
  have invM : Invariant installed (P ++ M) s w := splitM ▸ edge.inv
  have result := quiet_interval_draws census machine invM quiet
  intros
  refine ⟨P, mov, idle ++ push :: body ++ issue :: delay, vm, splitM, sourceM, ?_, ?_, result⟩
  · rw [parentInstruction_of_run choiceM selM, ripM']
  · intro x hx recorded
    simp only [List.mem_append, List.mem_cons, or_assoc] at hx
    rcases hx with mem | rfl | mem | rfl | mem
    · rw [(idleAll _ mem).1] at recorded; cases recorded
    · rw [pushPI] at recorded; exact absurd recorded (by decide)
    · have site : (0x401450 : BitVec 64) ∈ getrandomPrelude.sites := by
        rw [←trace]; exact List.mem_filterMap.mpr ⟨_,mem,recorded⟩
      revert site; decide
    · rw [record] at recorded; exact absurd recorded (by decide)
    · obtain ⟨_,_,on,_⟩ := parentInstruction_source recorded
      obtain ⟨task,f,ph | ⟨_,ph⟩⟩ := (span.continuous x mem).1 <;>
        have usr := on.2 <;> simp [f,ph,Task.Phase.isUser] at usr

/-- Forget the last-instruction information when only a draw-free span is needed. -/
theorem LastDrawCompletionHead.to_head (last : LastDrawCompletionHead) : DrawCompletionHead MachineInv := by
  intro h s w d u es c edge nr
  obtain ⟨pre,mov,rest,v,split,inv,rec,_,edges,empty⟩ := last edge nr
  obtain ⟨_,_,on,ip⟩ := parentInstruction_source rec
  exact ⟨pre,mov :: rest,mov.before,v,split,inv,on,ip,edges,empty⟩

/-- The next edge of a reached history starts where the previous one ended. -/
theorem next_before {pre post : List Edge} {x y : Edge} {t}
    (reach : Reached installed (pre ++ x :: y :: post) t) : y.before = x.after := by
  have path := (last_segment (e := x) (pre := pre) (post := y :: post) reach).2
  cases path with
  | cons => rfl

theorem last_after {pre : List Edge} {x : Edge} {t}
    (reach : Reached installed (pre ++ [x]) t) : x.after = t := by
  have path := (last_segment (e := x) (pre := pre) (post := []) reach).2
  cases path with
  | nil => rfl

/-- Every NSM ioctl completion at the ATTEST site follows PID 1's last step at
the acceptance target 0x402d20 (`acceptRow`); the edges in between are draw
edges completing no draw. -/
theorem ioctl_completion_accept
    (coverage : GateTransferCoverage)
    (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue) (census : AttestSiteSteps MachineInv) :
    IoctlCompletionAccept MachineInv := by
  intro h s w d u es c edge nr
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers, rfl⟩, _⟩ := attest_ioctl_completion issued machine edge nr
  obtain ⟨p, pending, num, _, _⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num
  rw [pid]
  intro p pending num
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
  have nr16 : Engine.syscallNumber p.entry.context = 16 := BitVec.toNat_inj.mp (num.symm.trans nr)
  have saved : SavedEntry s p.entry := ⟨p.task, found, .inl phase⟩
  have clear : enterSite s = none := enterSite_none_of_saved saved
  have hidden : Control.scrubContext s = none := by simp [Control.scrubContext, found, phase]
  have site : siteAt h s = .attest := gateSite_parent_of_ne_launch edge.site (by decide)
  obtain ⟨pre, first, tail, cursor, split1, _, mark, silent, pFirst, startInv⟩ :=
    Receive.attest_region_start coverage onlyStart replyFrame resumeFrame liveFrames retAligned
      visibleKept machine edge.inv site clear hidden
  -- the row at the pending ioctl
  have measured : Coverage.MeasuredEntry p.entry := by
    first | exact edge.machine.pid1Ctx.pending found phase
          | simpa only [phase] using edge.machine.pid1Ctx p.task found
  have retPC : p.entry.returnPoint.rip = 0x4000f8 := by
    simpa using attest_return_pc (nr := 16) measured (by rw [nr16]; rfl) (by simp)
  have here : Sub.Kept.Here s (Pid1Prov.savedIssueContext p.entry) :=
    .inr ⟨p.task, p.entry, found, .inl phase, rfl⟩
  have ripIssue : (Pid1Prov.savedIssueContext p.entry).RIP = 0x4000f6 := by
    simp [Pid1Prov.savedIssueContext, retPC]
  have onWrapper : ∃ q ∈ Sub.Pid1Crypto.acceptRow.live,
      Sub.Kept.onSpan h (Pid1Prov.savedIssueContext p.entry) q := by
    refine ⟨⟨0x4000e0, 0x4000f6, []⟩, by decide, ?_, ?_, List.nil_prefix⟩ <;> rw [ripIssue] <;> decide
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec0, sel0, anch, _, _, onRow, _⟩ :=
    Sub.Pid1Crypto.accept_holds edge.inv _ here onWrapper
  have rip0 : e0.before.RIP = 0x402d20 := by
    rcases anch with ⟨_, q, mem, lo, hi, _⟩ | ⟨q, mem, _⟩
    · simp [Sub.Pid1Crypto.acceptRow] at mem
      subst mem
      exact BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    · simp [Sub.Pid1Crypto.acceptRow] at mem
  -- every later context is on the row
  have onRow' : ∀ g x post, rest = g ++ x :: post → ∀ ctx, Sub.Kept.Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true →
      ∃ q ∈ Sub.Pid1Crypto.acceptRow.live ++ Sub.Pid1Crypto.acceptRow.anchors,
        Sub.Kept.onSpan (h0 ++ e0 :: g) ctx q := fun g x post eq ctx hx r => onRow g x post eq ctx hx r
  have notFirst : first ∉ e0 :: rest := by
    intro mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [parentInstruction_of_run dec0 sel0, rip0] at pFirst; exact absurd pFirst (by decide)
    · obtain ⟨g, post, eq⟩ := List.append_of_mem mem
      obtain ⟨j, _, selF, ripF⟩ := parentInstruction_source pFirst
      exact Sub.Pid1Crypto.accept_off (pc := 0x400d32) (by decide)
        (onRow' g first post eq _ (.inl (Control.activeContext selF.1 selF.2))
          (by change ReleasePC.reached first.before.RIP.toNat = true; rw [ripF]; decide +kernel))
        (by change first.before.RIP.toNat = 0x400d32; rw [ripF]; rfl)
  obtain ⟨g, tailEq, PEq⟩ := suffix_after_first (split1.symm.trans split) notFirst
  let M := e0 :: rest
  have quiet : ∀ g2 x rest2, M = g2 ++ x :: rest2 → x.call = none ∧
      (NetworkDecision x.decision = false →
        engineTurn x.before x.decision = false ∧ gateSite (h0 ++ g2) x.before x.decision = .attest) := by
    intro g2 x rest2 hM
    have tailSplit : tail = (g ++ g2) ++ x :: rest2 := by rw [tailEq]; simp [M] at hM ⊢; rw [hM]
    have hfull : Invariant installed (pre ++ first :: ((g ++ g2) ++ x :: rest2)) s w := by
      rw [← tailSplit, ← split1]; exact edge.inv
    have silent' : ∀ e ∈ (g ++ g2) ++ x :: rest2, enterSite e.before = none := by
      rw [← tailSplit]; exact silent
    have reg := Receive.attest_region_prefix coverage onlyStart replyFrame resumeFrame liveFrames
      retAligned visibleKept machine hfull silent' startInv
    have Qeq : pre ++ first :: (g ++ g2) = h0 ++ g2 := by rw [PEq]; simp
    rw [Qeq] at reg
    have hsplit : h = (h0 ++ g2) ++ x :: rest2 := by rw [split]; simp [M] at hM; simp [hM]
    have pos : h[(h0 ++ g2).length]? = some x := by rw [hsplit]; simp
    obtain ⟨v, snap⟩ := edge.inv.prefix _ x pos
    have take : h.take (h0 ++ g2).length = h0 ++ g2 := by rw [hsplit, List.take_left]
    rw [take] at snap
    have reach : Reached installed ((h0 ++ g2) ++ x :: rest2) s := hsplit ▸ edge.inv.reached
    have step := (last_segment (e := x) (pre := h0 ++ g2) (post := rest2) reach).1
    have siteX : siteAt (h0 ++ g2) x.before = .attest := by
      rw [← Qeq]
      exact siteAt_after_entry mark (fun e m => silent' e (List.mem_append_left _ m))
        (silent' x (List.mem_append_right _ List.mem_cons_self))
    have noReply : ∀ a, x.decision = .reply a → x.before.external.pendingSyscall? pid1 = none := by
      intro a dx
      cases hq : x.before.external.pendingSyscall? pid1 with
      | none => rfl
      | some q =>
        exfalso
        -- x is not e0 (a run step), so it lies in `rest`
        cases g2 with
        | nil =>
          simp [M] at hM
          rw [← hM.1, dec0] at dx; cases dx
        | cons y g3 =>
          simp only [M, List.cons_append, List.cons.injEq] at hM
          obtain ⟨_, hrest⟩ := hM
          obtain ⟨fq, phq, _⟩ := Contracts.Attempt.ref_task q
          have hereX : Sub.Kept.Here x.before (Pid1Prov.savedIssueContext q.entry) :=
            .inr ⟨q.task, q.entry, fq, .inl phq, rfl⟩
          have stepR : Engine.step P x.before (.reply a) = .next x.after x.events := dx ▸ step
          cases reg.region with
          | pending task' entry' f'' ph'' r'' _ _ _ _ _ =>
            rw [fq] at f''; cases f''; rw [phq] at ph''; cases ph''
            rcases r'' with ⟨ret16, n16⟩ | ⟨ret318, _⟩
            · have sel := attest_ioctl_reply_selected snap (machine snap) q hq n16 stepR
              cases rest2 with
              | nil =>
                have eqs : x.after = s := last_after (pre := h0 ++ y :: g3) (by simpa using reach)
                have user := sel.1.2
                rw [eqs] at user
                simp [found, phase, Task.Phase.isUser] at user
              | cons y2 post =>
                have adj : y2.before = x.after :=
                  next_before (pre := h0 ++ y :: g3) (post := post) (by simpa using reach)
                have selY : Control.selected y2.before := adj ▸ sel.1
                have ripY : y2.before.RIP = 0x4000f8 := adj ▸ sel.2
                exact Sub.Pid1Crypto.accept_off (pc := 0x4000f8) (by decide)
                  (onRow' (g3 ++ [x]) y2 post (by rw [hrest]; simp) _
                    (.inl (Control.activeContext selY.1 selY.2))
                    (by change ReleasePC.reached y2.before.RIP.toNat = true; rw [ripY]; decide +kernel))
                  (by change y2.before.RIP.toNat = 0x4000f8; rw [ripY]; rfl)
            · have rip318 : (Pid1Prov.savedIssueContext q.entry).RIP = 0x400155 := by
                simp [Pid1Prov.savedIssueContext, ret318]
              exact Sub.Pid1Crypto.accept_off (pc := 0x400155) (by decide)
                (onRow' g3 x rest2 hrest _ hereX (by rw [rip318]; decide +kernel))
                (by rw [rip318]; rfl)
          | proOp solo _ _ | proSwitch solo _ _ _ _ _ _ | sub solo _ _ _ _ _ _
          | crypto solo _ _ _ _ _ _ _ _ | main solo _ | startExit solo _ | panic solo _ =>
            obtain ⟨t', f', u'⟩ := solo.user
            change x.before.external.task? pid1 = some t' at f'
            rw [fq] at f'; cases f'; rw [phq] at u'; cases u'
    obtain ⟨call, turn, gs⟩ := region_edge_quiet snap reg step siteX noReply
    exact ⟨call, fun _ => ⟨turn, gs⟩⟩
  have invM : Invariant installed (h0 ++ M) s w := split ▸ edge.inv
  have result := quiet_interval_draws census machine invM quiet
  intros
  exact ⟨h0, M, e0.before, w0, split, inv0, sel0, rip0, result⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
