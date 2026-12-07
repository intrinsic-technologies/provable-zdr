import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Tail
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Seal
import ProvableZdr.Gate.Proof.Pid1Prov.PrepReturnFrame
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.CallSetup.WrapperFirst
import ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietTail
import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ForkReply
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentSlot
import ProvableZdr.Gate.Contracts.Launch.Setup
import ProvableZdr.Gate.Census.Rows.F4011a0P09

/-! # Path B: the failed-fork branch 0x4037ad into the no-child join

Backwards from the `js` at 0x4037ad: the `test rax, rax` at 0x4037aa set SF from RAX; the last
arrival at 0x4037aa is the fork wrapper's `ret`, whose frame is the fork CALL at 0x4037a5. Inside
that frame lie the wrapper's first issue and first reply (`wrapper_first_issue_reply`). After the
reply PID 1 stands on the wrapper's `ret` (0x400216, `fork_reply_frames`), so until the matched
`ret` no PID-1 instruction runs and its context is kept (`matched_ret_tail_visible`, a Solo-free
form of the main proof's `matched_ret_tail_idle`). Hence RAX at the test is the reply's result `n`
(`reached_parent_fork_return_value`), and the taken `js` gives `n < 0`. The monitor accepted that
reply, so the session was forking and took `.forkResult false` (`failedFork_observe`);
`failed_fork_before_release` lands in `.waitingToReply`. No child exists, so PID 1 is `Solo` and
every later edge is silent. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Census.F4011a0P09 Receive
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUserProofs.Bridge

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "SoloOfNoChild" =>
  privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.solo_of_selected_noChild

/-- The monitor across an accepted PID-1 fork reply with a negative result: the session was
forking and takes `.forkResult false`. -/
theorem failedFork_observe {a : Monitor} {e : Edge} {c : Call} {n : Int} (seen : e.call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (result : c.result = some n) (neg : n < 0)
    (valid : (observe installed a e).valid = true) :
    ∃ keys i k r, a.session.phase = .forking keys i k r ∧
      (observe installed a e).session = step a.session (.forkResult false) := by
  obtain ⟨b,_,qb,_,_,_,_,_,_,_,_,same,_,outcome⟩ := Contracts.Reply.at_call seen who (.inl nr) valid
  rcases outcome with ⟨none,_⟩ | ⟨m,some,obs⟩
  · rw [result] at none; cases none
  rw [result] at some
  cases some
  rw [obs] at valid ⊢
  rw [← same]
  revert valid
  rcases c with ⟨tid,num,args,res⟩
  change num = 57 at nr
  subst nr
  rw [Contracts.Attempt.requestStep_def]
  dsimp only [Id.run,pure,bind]
  split
  case h_3 =>
    split
    · rename_i keys i k r phase
      split
      · intro bad; simp at bad
      · intro _
        refine ⟨keys,i,k,r,phase,?_⟩
        rw [Receive.feed_session,Contracts.Attempt.modifyAttempt_session]
        have pos : decide (n > 0) = false := decide_eq_false (by omega)
        rw [pos]
    · intro bad; simp at bad
  all_goals (exfalso; first | omega | simp_all)

/-- Solo-free form of `matched_ret_tail_idle` (`CallSetup/WrapperQuietTail.lean`): from a state
where PID 1's context stands on a `ret`, inside a frame no earlier edge of the interval pushed,
no PID-1 instruction runs before the path ends, and PID 1's context is kept on every edge. -/
theorem matched_ret_tail_visible {body above before s rest t} (span : FrameInterval body above)
    (split : body = before ++ rest) (path : DispatcherPath s rest t)
    (clean : ∀ e ∈ before, ∀ g, stackChange e ≠ .push g)
    (source : ∀ e ∈ rest, (∃ h w, Invariant installed h e.before w) ∧ MachineInv e.before)
    {ctx : Machine.ThreadContext} (site : WrapperRetSite ctx.RIP) (shown : Control.scrubContext s = some ctx) :
    Control.scrubContext t = some ctx ∧
      ∀ e ∈ rest, parentInstruction e = none ∧ Control.scrubContext e.before = some ctx ∧
        Control.scrubContext e.after = Control.scrubContext e.before := by
  induction path generalizing before with
  | nil => exact ⟨shown,by simp⟩
  | @cons s d u es tail t step _ _ ih =>
    let x : Edge := ⟨s,d,u,es⟩
    obtain ⟨⟨h0,w0,inv0⟩,mi0⟩ := source x List.mem_cons_self
    cases seen : parentInstruction x with
    | some pc =>
      obtain ⟨i,run,sel,_⟩ := parentInstruction_source seen
      change d = .run i at run
      subst run
      have same : Machine.ThreadContext.capture s = ctx :=
        Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
      have here : WrapperRetSite s.RIP := by rw [← same] at site; exact site
      have pop := (gate_ret_execution inv0.endpoint.refined.machine sel here.1 here.2.1 here.2.2 step).2.1
      obtain ⟨e,mem,g,pushed⟩ := span.pop_after_push split pop
      exact (clean e mem g pushed).elim
    | none =>
      have peers : Control.scrubContext u = Control.scrubContext s :=
        KernelFrame.peer_scrubContext inv0 mi0 step shown seen
      have kept : stackChange x = .keep := by
        by_cases run : ∃ i, d = .run i
        · obtain ⟨i,rfl⟩ := run
          have notSel : ¬ Control.selected s := fun sel => by
            simp [x,parentInstruction,sel.1,sel.2] at seen
          unfold stackChange
          simp [x,notSel]
        · exact stackChange_of_nonrun (e := x) (fun i eq => run ⟨i,eq⟩)
      have next : body = (before ++ [x]) ++ tail := by simpa [List.append_assoc,x] using split
      have prior (e : Edge) (member : e ∈ before ++ [x]) (g : CallFrame) : stackChange e ≠ .push g := by
        rcases List.mem_append.mp member with old | last
        · exact clean _ old _
        · obtain rfl := List.mem_singleton.mp last
          rw [kept]; intro eq; contradiction
      obtain ⟨final,later⟩ := ih next prior (fun e mem => source e (List.mem_cons_of_mem _ mem))
        (peers.trans shown)
      refine ⟨final,?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨seen,shown,peers⟩
      · exact later e rest

/-- Generalisation of `lastPrepReturn_of_table` (`Pid1Prov/PrepReturnFrame.lean`, a copy of its
proof) to any call continuation passing its eight decidable checks. -/
theorem lastWrapperReturn {target : BitVec 64} {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (rows : 0x400000 < target.toNat ∧ target.toNat < 0x407000 ∧ gateDirectSources target.toNat = [] ∧
      target.toNat ∉ ReleasePC.repeatString ∧ target.toNat ∉ indirectTargets ∧
      (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ target.toNat) ∧
      (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ target.toNat) ∧
      (∀ p ∈ (previousStart target.toNat).toList, gateCallLength p = some 5))
    (here : parentAt s target) :
    ∃ pre r idle v i f older, h = pre ++ r :: idle ∧ Invariant installed pre r.before v ∧
      r.decision = .run i ∧ Control.selected r.before ∧
      Engine.step P r.before (.run i) = .next r.after r.events ∧ parentAt r.after target ∧
      Pid1Phase.RetSuccessor r.before ∧ callStack pre = f :: older ∧ stackPtr r.before = f.slot ∧
      f.continuation = target ∧ ∀ x ∈ idle, idleAt x target := by
  obtain ⟨lo,hi,direct,rep,ind,crypto,noSys,adjacent⟩ := rows
  obtain ⟨front,r,idle,v,cut,before,step,arrived,changed,quiet,_⟩ := last_arrival inv
    (fun eq => by rw [eq] at lo; exact (Nat.lt_irrefl _ lo)) here
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  obtain ⟨i,decision,on⟩ : ∃ i, r.decision = .run i ∧ Control.selected r.before := by
    cases seen : parentInstruction r with
    | none => exact (changed ⟨seen,passiveArrival noSys before mi step seen arrived⟩).elim
    | some pc =>
      obtain ⟨i,decision,on,_⟩ := parentInstruction_source seen
      exact ⟨i,decision,on⟩
  have ran := decision ▸ step
  change Engine.step P r.before (.run i) = .next r.after r.events at ran
  have op : Pid1Phase.RetSuccessor r.before := by
    cases strict_run_census_at before on ran (extra.stack.toSS.switch.bound on) with
    | syscall t entry found phase _ =>
      obtain ⟨ctx,vis,_⟩ := arrived
      simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
    | ordinary row cases_ =>
      have sel : Control.selected r.after := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      have dst := (parentAt_selected_eq sel arrived).symm
      rcases cases_ with live | static | ret
      · rcases live_gate_arrival live ran arrived (Nat.le_of_lt lo) hi with silent | ⟨_,_,_,_,_,call⟩
        · have impossible := silent.1; simp [parentInstruction,on.1,on.2] at impossible
        · exact (crypto _ call.call rfl).elim
      · have noBranch {z : KernelState} (low : 0x400000 ≤ z.RIP.toNat) (high : z.RIP.toNat < 0x407000)
            (actual : relativeBranchAt z.RIP.toNat = some target) : False := by
          have origin := relative_source_listed low high (Nat.le_of_lt lo) hi actual
          rw [direct] at origin; cases origin
        rcases static with adj | ⟨low,high,br⟩ | repeated | indirect
        · have prev : previousStart target.toNat = some r.before.RIP.toNat := dst ▸ adj
          obtain ⟨low,high,br⟩ := direct_call_target before.endpoint.refined.machine on
            (adjacent _ (by rw [prev]; exact List.mem_cons_self)) ran arrived
          exact (noBranch low high br).elim
        · exact (noBranch low high (dst ▸ br)).elim
        · exact (rep (dst ▸ repeated)).elim
        · exact (ind (dst ▸ indirect)).elim
      · exact ret
  obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS before on op.1 op.2.1 op.2.2
  obtain ⟨rip,_,tables⟩ := gate_ret_step before.endpoint.refined.machine on op.1 op.2.1 op.2.2 ran
  have sel : Control.selected r.after := by simpa only [Control.selected,tables] using on
  have eq := (extra.liveFrames f (stack ▸ List.mem_cons_self)).stackTop_eq on top
  exact ⟨front,r,idle,v,i,f,older,cut,before,decision,on,ran,arrived,op,stack,top,
    eq.symm.trans (rip.symm.trans (parentAt_selected_eq sel arrived).symm),quiet⟩

/-- Copy of the private `retiredOutside` (`Pid1Prov/ClockReply.lean`) for the fork wrapper. -/
theorem retiredOutsideFork {s : KernelState} (ret : Pid1Phase.RetSuccessor s) :
    ¬(s.RIP ∈ forkSyscallPrelude.sites ∨ s.RIP = forkSyscallPrelude.issue) := by
  have checked : ((forkSyscallPrelude.issue :: forkSyscallPrelude.sites).map BitVec.toNat).all
      (fun n => Qemu.image.byte (0x23000 + (n - 0x400000)) != 0xc3) = true := by decide +kernel
  intro present
  have member : s.RIP ∈ forkSyscallPrelude.issue :: forkSyscallPrelude.sites := List.mem_cons.mpr present.symm
  exact (bne_iff_ne.mp (List.all_eq_true.mp checked _ (List.mem_map_of_mem member))) ret.2.2

/-- Every edge of a reached history has an invariant at its source. -/
theorem member_invariant {h s w} (inv : Invariant installed h s w) :
    ∀ e ∈ h, ∃ g c, Invariant installed g e.before c := by
  intro e mem
  obtain ⟨n,pos⟩ := List.getElem?_of_mem mem
  obtain ⟨c,src⟩ := inv.prefix n e pos
  exact ⟨_,c,src⟩

/-- The source facts at an earlier edge's source. -/
theorem sourceFacts_at {h s pre e tail} (src : SourceFacts h s) (cut : h = pre ++ e :: tail) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact ⟨mi,extra,fun {front x rest} split => src.past (pre := front) (tail := rest ++ e :: tail) (by simp [cut,split])⟩

/-- PID 1 is visible at the source of each edge of a list. -/
def VisibleAll (l : List Edge) : Prop := ∀ e ∈ l, ∃ pc, parentAt e.before pc

theorem visible_selected {s : KernelState} (sel : Control.selected s) : ∃ pc, parentAt s pc :=
  ⟨_,_,Control.activeContext sel.1 sel.2,rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Path B.** At a selected arrival at the fork-result branch 0x4037ad whose SF is set (so the
branch is taken), with no outstanding child, the session waits to send the not-started reply. -/
theorem forkFailed_session {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (noChild : outstandingChild h = none)
    (sel : Control.selected s) (pc : s.RIP = 0x4037ad) (taken : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true) :
    Solo pid1 s ∧ ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f := by
  -- the test at 0x4037aa and the idle edges after it
  obtain ⟨pre2,e2,idle2,_,i2,split2,before2,run2,on2,step2,_,quiet2,origin2⟩ :=
    lastBranch (target := 0x4037ad) inv src.extra.transfers src.prefixMachine (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have ip2 : e2.before.RIP = 0x4037aa := by
    rcases origin2 with adj | listed
    · have prev : previousStart (0x4037ad : BitVec 64).toNat = some 0x4037aa := by decide +kernel
      rw [prev] at adj
      exact BitVec.eq_of_toNat_eq (Option.some.inj adj).symm
    · have list : gateDirectSources (0x4037ad : BitVec 64).toNat = [] := by decide +kernel
      rw [list] at listed; cases listed
  obtain ⟨effect2,_,ext2⟩ := row4037aa.step before2.endpoint.refined.machine on2 ip2 step2
  have sf2 := (Launch.testFlags_self_s_z_o (u := e2.after) (v := e2.before.regValue .rax) effect2.flags).1
  have src2 := sourceFacts_at src split2
  have vis2 : VisibleAll (e2 :: idle2) := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact visible_selected on2
    · exact ⟨_,(quiet2 x later).2.1⟩
  have child2 : outstandingChild pre2 = none := by
    rw [← outstanding_visible_suffix (pre := pre2) vis2,← split2]; exact noChild
  have solo2 : Solo pid1 e2.before := SoloOfNoChild before2 child2 on2
  have solo2' : Solo pid1 e2.after := solo2.of_tables (by unfold KernelTables; rw [ext2])
  have path2 := (last_segment (e := e2) (split2 ▸ inv.reached)).2
  obtain ⟨soloS,view2,quietIdle2⟩ := passive_path path2 solo2' (fun x mem => (quiet2 x mem).1)
  have sfE2 : (StatusFlags.ofRFLAGS e2.after.RFLAGS).SF = true := by rw [view2.cpu] at taken; exact taken
  have neg2 : (e2.before.regValue .rax).msb = true := sf2.symm.trans sfE2
  -- the fork wrapper's RET and the idle edges after it
  obtain ⟨pre3,r3,idle3,_,i3,f,older,split3,before3,run3,on3,step3,arrived3,op3,stack3,top3,_,quiet3⟩ :=
    lastWrapperReturn before2 src2 (by decide +kernel) ⟨_,Control.activeContext on2.1 on2.2,ip2⟩
  have src3 := sourceFacts_at src2 split3
  obtain ⟨_,_,ext3⟩ := gate_ret_step before3.endpoint.refined.machine on3 op3.1 op3.2.1 op3.2.2 step3
  have vis3 : VisibleAll (r3 :: idle3) := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact visible_selected on3
    · exact ⟨_,(quiet3 x later).2.1⟩
  have child3 : outstandingChild pre3 = none := by
    rw [← outstanding_visible_suffix (pre := pre3) vis3,← split3]; exact child2
  have solo3 : Solo pid1 r3.before := SoloOfNoChild before3 child3 on3
  have solo3' : Solo pid1 r3.after := solo3.of_tables (by unfold KernelTables; rw [ext3])
  have path3 := (last_segment (e := r3) (split3 ▸ before2.reached)).2
  obtain ⟨_,view3,quietIdle3⟩ := passive_path path3 solo3' (fun x mem => (quiet3 x mem).1)
  have raxView : e2.before.regValue .rax = r3.after.regValue .rax := register_view view3 .rax
  -- the frame of the fork CALL
  have saved3 := src3.extra.liveFrames f (stack3 ▸ List.mem_cons_self)
  obtain ⟨pre4,body4,c4,j4,split4,_,interval4,before4,choose4,on4,ordinary4,prev4,_,read3,word3,_⟩ :=
    ret_origin_of_slot before3 on3 op3.1 op3.2.1 op3.2.2 step3 arrived3 stack3 saved3 top3
  rcases f with ⟨⟨k,d,a,events⟩,len⟩
  change d = .run j4 at choose4
  subst choose4
  change Invariant installed pre4 k c4 at before4
  change Control.selected k at on4
  change Ordinary pid1 k j4 a at ordinary4
  have callPC : k.RIP = 0x4037a5 := BitVec.toNat_inj.mp (Option.some.inj
    (prev4.symm.trans (by decide +kernel : previousStart (0x4037aa : BitVec 64).toNat = some 0x4037a5)))
  have pushRun := (last_segment (e := ⟨k,.run j4,a,events⟩) (split4 ▸ before3.reached)).1
  have silentPush : events = [] := (Step.Result.next.inj (pushRun.symm.trans ordinary4.step)).2
  subst silentPush
  subst split4
  let push : Edge := ⟨k,.run j4,a,[]⟩
  have sp : stackPtr k = 0x4479d0 := BitVec.toNat_inj.mp (before4.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on4.1 on4.2) (.inl (by change 0x4011b1 ≤ k.RIP.toNat ∧ k.RIP.toNat ≤ 0x4057e4; rw [callPC]; decide)))
  have slot : pushAddr k = 0x4479c8 := by change stackPtr k - 8 = _; rw [sp]; rfl
  have soloK := dispatcher_solo before4.endpoint on4 (by rw [callPC]; decide +kernel)
  have direct : gateCallLength k.RIP.toNat = some 5 := by rw [callPC]; decide +kernel
  have target : relativeBranchAt k.RIP.toNat = some forkSyscallPrelude.entry := by rw [callPC]; decide +kernel
  have issued := wrapper_first_issue_reply forkSyscallPrelude before3 soloK ordinary4 direct target
    (by rw [slot]; decide) (by rw [slot]; decide) on3 (retiredOutsideFork op3)
  obtain ⟨row,_,atPC,_⟩ := gateCallSite_of_length direct
  have tabs := (row.enter before4.endpoint.refined.machine on4 atPC ordinary4.step).2.2.2.1
  have soloA := soloK.of_tables tabs
  have entryPC : a.RIP = forkSyscallPrelude.entry := (step4037a5 before4 on4 callPC ordinary4.step).2.2.1
  obtain ⟨setup,issue,delay,reply,rest,answers,task,entry,split5,early,record,cur,found,_,waiting,decision,
    current,look,ph,_,nr5,back,_,stepR,suffix⟩ := issued
  -- the fork reply
  obtain ⟨call,pending,_,ent⟩ := pendingSyscall?_of current look ph
  have num : Engine.syscallNumber call.entry.context = 57 := ent ▸ nr5
  have retPC : call.entry.returnPoint.rip = 0x400216 := ent ▸ back
  let preR := pre4 ++ push :: (setup ++ issue :: delay)
  let tail3 := idle3 ++ e2 :: idle2
  let afterR := rest ++ r3 :: tail3
  have whole : h = preR ++ reply :: afterR := by
    simp [preR,afterR,tail3,push,split2,split3,split5]
  obtain ⟨vR,archR⟩ := inv.prefix preR.length reply (by simp [whole])
  have atR : Invariant installed preR reply.before vR := by simpa [whole] using archR
  have srcR := sourceFacts_at src whole
  have notify : call.task.rseqNotify = false :=
    srcR.extra.prefixRest.noNotify pid1 call.task (Option.get_mem call.present)
  obtain ⟨userR,ripR,_,_⟩ := fork_reply_frames_copy atR pending num notify stepR
  -- no PID-1 instruction between the reply and the matched RET
  have machine (x : Edge) (mem : x ∈ pre4 ++ push :: body4) : ∃ g, Control.MachineControl g x.before := by
    obtain ⟨g,c,prior⟩ := member_invariant before3 x mem
    exact ⟨g,prior.endpoint.refined.machine⟩
  have inside := (last_segment (e := push) before3.reached).2
  have keep : ∀ pc ∈ forkSyscallPrelude.issue :: forkSyscallPrelude.sites, gateKeepsFrames pc.toNat = true :=
    fun pc mem => List.all_eq_true.mp (by decide +kernel :
      ((forkSyscallPrelude.issue :: forkSyscallPrelude.sites).map BitVec.toNat).all gateKeepsFrames = true)
      _ (List.mem_map_of_mem mem)
  have clean := wrapper_prefix_no_younger forkSyscallPrelude inside split5
    (fun x mem => machine x (List.mem_append_right _ (List.mem_cons_of_mem _ mem))) soloA entryPC keep early record
    cur found ph waiting decision
  have cut : body4 = (setup ++ issue :: delay ++ [reply]) ++ rest := by simp [split5]
  have restSource : ∀ x ∈ rest, (∃ g c, Invariant installed g x.before c) ∧ MachineInv x.before := by
    intro x mem
    have inH : x ∈ h := by rw [whole]; simp [afterR,mem]
    exact ⟨member_invariant inv x inH,src.prefixMachine x inH⟩
  have retSite : WrapperRetSite (Machine.ThreadContext.capture reply.after).RIP := by
    change WrapperRetSite reply.after.RIP
    rw [ripR,retPC]; unfold WrapperRetSite; decide +kernel
  obtain ⟨shownR3,restFacts⟩ := matched_ret_tail_visible interval4 cut suffix clean restSource retSite
    (Control.activeContext userR.1 userR.2)
  have atRet : r3.before.RIP = 0x400216 := by
    have same := Option.some.inj ((Control.activeContext on3.1 on3.2).symm.trans shownR3)
    have rips := congrArg Machine.ThreadContext.RIP same
    change r3.before.RIP = reply.after.RIP at rips
    rw [rips,ripR,retPC]
  -- the reply's result is RAX after the RET
  have replyEq : reply = ⟨reply.before,.reply answers,reply.after,reply.events⟩ := by
    rcases reply with ⟨b,d,a,es⟩
    change d = _ at decision
    subst decision; rfl
  have r3Eq : r3 = ⟨r3.before,.run i3,r3.after,r3.events⟩ := by
    rcases r3 with ⟨b,d,a,es⟩
    change d = _ at run3
    subst run3; rfl
  have h3 : h = (preR ++ reply :: rest) ++ r3 :: tail3 := by simp [whole,afterR]
  obtain ⟨vA,invA⟩ := Cleanup.archived_edge_successor (h3 ▸ inv)
  have shaped : Invariant installed (((preR ++ [⟨reply.before,.reply answers,reply.after,reply.events⟩]) ++ rest) ++
      [⟨r3.before,.run i3,r3.after,r3.events⟩]) r3.after vA := by
    rw [← replyEq,← r3Eq]; simpa using invA
  obtain ⟨_,_,n,obs,value,_⟩ := Cleanup.reached_parent_fork_return_value shaped pending num
    (fun x mem => (restFacts x mem).2.2) on3 atRet read3 word3
  have neg : n < 0 := by
    rw [← value,← raxView]
    exact BitVec.toInt_neg_of_msb_true neg2
  -- the monitor at the reply
  have validR : (monAt installed (preR ++ [reply])).valid = true :=
    Launch.monAt_valid_prefix _ _ afterR (by simpa [whole] using inv.endpoint.monitor)
  have stepMon : monAt installed (preR ++ [reply]) =
      {observe installed (monAt installed preR) reply with pos := (monAt installed preR).pos + 1} := by
    simp [monAt,monitor,List.foldl_append]
  rw [stepMon] at validR
  have seen : reply.call = some ⟨pid1,57,Engine.syscallArguments call.entry.context,some n⟩ :=
    (congrArg Edge.call replyEq).trans obs
  obtain ⟨keys,i,kill,replyAt,phaseR,sessR⟩ := failedFork_observe seen rfl rfl rfl neg validR
  obtain ⟨f,sealed⟩ := sealRep_of_serving (h := preR) (keys := keys) (i := i) (by rw [phaseR]; rfl)
  have afterPhase : (monAt installed (preR ++ [reply])).session.phase = .waitingToReply keys i replyAt f := by
    rw [stepMon]
    change (observe installed (monAt installed preR) reply).session.phase = _
    rw [sessR]
    have shape : (monAt installed preR).session =
        {(monAt installed preR).session with phase := .forking keys i kill replyAt} := by
      rw [← phaseR]
    rw [shape,failed_fork_before_release _ keys i kill replyAt f sealed]
    rfl
  -- PID 1 is alone from the reply on, so every later edge is silent
  have visRest : VisibleAll rest := fun x mem => ⟨_,_,(restFacts x mem).2.1,rfl⟩
  have pre3Eq : (preR ++ [reply]) ++ rest = pre4 ++ push :: body4 := by simp [preR,push,split5]
  have childR : outstandingChild (preR ++ [reply]) = none := by
    rw [← outstanding_visible_suffix (pre := preR ++ [reply]) visRest,pre3Eq]; exact child3
  obtain ⟨vB,invB⟩ := Cleanup.archived_edge_successor (whole ▸ inv)
  have soloR : Solo pid1 reply.after := SoloOfNoChild invB childR userR
  obtain ⟨_,_,quietRest⟩ := passive_path suffix soloR (fun x mem => (restFacts x mem).1)
  have quiet : ∀ x ∈ afterR, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests := by
    intro x mem
    simp only [afterR,tail3,List.mem_append,List.mem_cons] at mem
    rcases mem with inRest | rfl | inIdle3 | rfl | inIdle2
    · exact quietRest x inRest
    · exact ⟨run_call run3,congrArg (fun k : KernelData => k.drivers.nsmRequests) ext3⟩
    · exact quietIdle3 x inIdle3
    · exact ⟨run_call run2,by rw [ext2]⟩
    · exact quietIdle2 x inIdle2
  have validAll : (monAt installed ((preR ++ [reply]) ++ afterR)).valid = true := by
    simpa [whole] using inv.endpoint.monitor
  obtain ⟨sessionH,_,_⟩ := Pid1Prov.quietMonitor validAll quiet
  refine ⟨soloS,keys,i,replyAt,f,?_,sealed⟩
  rw [whole,show preR ++ reply :: afterR = (preR ++ [reply]) ++ afterR by simp,sessionH]
  exact afterPhase

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
