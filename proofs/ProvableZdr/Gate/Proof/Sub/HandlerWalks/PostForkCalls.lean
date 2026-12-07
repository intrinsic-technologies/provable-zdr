import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadRanges
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.MonitorRows
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Kept
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReplyQuietCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.RetryNumbers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PauseHistory
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperReady
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadPeers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKinds

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- The actual quiet projections for an observed post-fork PID-1 call. -/
theorem quiet_of_decision {h s w d u es c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (cs : CallStep h ⟨s,d,u,es⟩ c i q)
    (site : siteAt h s = .launch) (number : c.nr ∈ [0,3,57,61,62,230]) (iterator : LaunchReadWaitIterator)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (hidden : ChildStepHiddenParentFrame)
    (retry : ∀ tid ans, d = .resume tid ans → c.nr ∈ [0,61,230])
    (pipe : c.nr ∈ [0,3] → ∀ f, (Edge.mk s d u es).callFile c = some f → ∃ id, f.target = .pipe id) :
    es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  rcases Contracts.Attempt.call_cases cs.call with ⟨a, choice, _⟩ | ⟨a,choice⟩
  · change d = .reply a at choice
    subst d
    exact replyQuiet _ number a inv mi step cs.call cs.tid rfl pipe
  · have actual : d = .resume pid1 a := (choice.trans (congrArg (fun t => Decision.resume t a) cs.tid))
    subst d
    obtain ⟨_,t,en,wait,found,phase,num,_,_⟩ := Contracts.Attempt.call_resume rfl cs.call
    have allowed := retry pid1 a rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    suffices es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from ⟨by simp [this.1],this.2⟩
    rcases allowed with read | child | sleep
    · obtain ⟨file,rfl⟩ := (iterator inv mi site found phase (BitVec.eq_of_toNat_eq (num.symm.trans read))).scalar
      obtain ⟨ev,log,_⟩ := pipe_retry_frame inv found phase rfl trivial (fun _ => rfl) step
      exact ⟨ev,log⟩
    · obtain ⟨target,addr,usage,rfl⟩ := wait4_retry_reason @machine hidden inv found phase (num.symm.trans child)
      exact child_retry_quiet inv found phase step
    · obtain ⟨timer,rfl⟩ := sleep_retry_reason @machine hidden inv found phase (num.symm.trans sleep)
      obtain ⟨_,ev,log,_⟩ := sleep_resume_frame inv mi found phase (num.symm.trans sleep) step
      exact ⟨ev,log⟩

theorem PeerRows.domains {e : Edge} (peers : PeerRows e) (init : Pid1ProcessFacts e.before.external) :
    (∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks) ∧
    ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes := by
  obtain ⟨t, found, _⟩ := init.task
  obtain ⟨p, group, _⟩ := init.group
  constructor
  · intro tid present
    apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
    change (e.before.external.task? tid).isSome = true
    by_cases root : tid = pid1
    · simp [root, found]
    · rw [← peers.tasks tid root]
      exact Std.TreeMap.mem_iff_isSome_getElem?.mp present
  · intro pid present
    apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
    change (e.before.external.process? pid).isSome = true
    by_cases root : pid = .namespaceInit
    · simp [root, group]
    · rw [← peers.groups pid root]
      exact Std.TreeMap.mem_iff_isSome_getElem?.mp present

/-- A call's recorded result is a signed 64-bit return value. -/
theorem result_bound {e : Edge} {c : Call} {n : Int} (call : e.call = some c)
    (result : c.result = some n) : n < 2^63 := by
  have bounded (v : Option (BitVec 64)) (eq : v.map BitVec.toInt = some n) : n < 2^63 := by
    cases v with
    | none => contradiction
    | some bits =>
      cases Option.some.inj eq
      exact BitVec.toInt_lt (x := bits)
  rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · obtain ⟨_, _, _, _, value⟩ := Contracts.Attempt.call_reply dec call
    exact bounded _ (value.symm.trans result)
  · obtain ⟨_, _, _, _, _, _, _, _, value⟩ := Contracts.Attempt.call_resume dec call
    exact bounded _ (value.symm.trans result)

/-- A mismatched wait cannot reap an outstanding child at a wrapped alias of the target PID. -/
theorem wait_mismatch_kept {h w e c i q tid n} (src : CallSource h w e c i q)
    (nr : c.nr = 61) (result : c.result = some n) (child : q.child = some tid)
    (argument : c.args.arg1 = BitVec.ofNat 64 tid.val) (_flags : c.args.arg3 = 0)
    (diff : n ≠ Int.ofNat tid.val) : childAfter (outstandingChild h) e = outstandingChild h := by
  have small := ((src.inv.endpoint.refined.attempts.processes i q src.cs.active.2).child tid child).2.1
  change tid.val < 2^22 at small
  have bound := result_bound src.cs.call result
  cases tracked : outstandingChild h with
  | none => simp [childAfter, src.cs.call, src.cs.tid, nr, result]
  | some other =>
    have different : ¬(n = Int.ofNat other.val ∧ c.args.arg1 = BitVec.ofNat 64 other.val ∧ c.args.arg3 = 0) := by
      rintro ⟨rfl, eq, _⟩
      change (other.val : Int) < 2^63 at bound
      have val := congrArg BitVec.toNat (argument.symm.trans eq)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at val
      exact diff (congrArg Int.ofNat val.symm)
    simp only [childAfter, src.cs.call, src.cs.tid, ne_eq, not_true_eq_false, ite_false, nr, result, different]
/-- Reduces a passive call's lifetime to peer rows and the accounting of a mismatched wait. -/
theorem passive_lifetime {h w e c i q} (src : CallSource h w e c i q) (how : PassiveCall c q)
    (rows : PeerRows e) (after : ParentAfter e) : ChildLifetime (h ++ [e]) e.after := by
  obtain ⟨tasks, groups⟩ := rows.domains src.inv.endpoint.pid1Process
  apply lifetime_kept src.inv.endpoint.refined.lifetime after _ tasks groups
  cases how with
  | blocked result nr => exact childAfter_kept _ src.cs.call src.cs.tid (by simp_all <;> omega) fun _ => result
  | close nr | sleep nr | readError nr _ _ =>
    exact childAfter_kept _ src.cs.call src.cs.tid (by simp [nr]) (fun wait => by omega)
  | waitMismatch nr res child arg flags nonneg diff =>
    exact wait_mismatch_kept src nr res child arg flags diff

/-- A post-fork close is an issued reply, since the only retried numbers are read, wait4
and clock_nanosleep. Its peer rows and its descriptor effect come from the close handler. -/
theorem close_properties {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 3)
    (retry : ∀ tid ans, d = .resume tid ans → c.nr ∈ [0,61,230])
    (pipes : ∀ f, (Edge.mk s d u es).callFile c = some f → ∃ id, f.target = .pipe id) :
    PeerRows ⟨s,d,u,es⟩ ∧ (NoGatePipes s → NoGatePipes u) := by
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨p,v,k,_,how,_,empty,_,post,_⟩ := close_reply_frame inv mi step call who nr pipes
    have tasks := (how.kept inv.endpoint.noKvm).2.1
    have groups := how.processes inv.endpoint.noKvm
    refine ⟨⟨empty, ?_, ?_⟩, noGatePipes_close_reply inv mi step call who nr pipes⟩
    · intro tid other
      change u.external.task? tid = _
      rw [post, LinuxUserProofs.task?_setTask, ite_eq_right (Ne.symm other)]
      simp only [KernelData.task?, tasks]
    · intro pid _
      change u.external.process? pid = _
      rw [post]
      change k.process? pid = _
      simp only [KernelData.process?, groups]
  · have allowed := retry _ _ dec
    rw [nr] at allowed
    contradiction

/-- Among the six launch calls only read, wait and sleep may leave the result unset. -/
theorem pending_numbers {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (numbers : c.nr ∈ [0,3,57,61,62,230]) (retry : ∀ tid ans, d = .resume tid ans → c.nr ∈ [0,61,230])
    (pipe : c.nr ∈ [0,3] → ∀ f, (Edge.mk s d u es).callFile c = some f → ∃ id, f.target = .pipe id)
    (blocked : c.result = none) : c.nr ∈ [0,61,230] := by
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at numbers ⊢
    rcases numbers with read | close | fork | wait | kill | sleep
    · exact .inl read
    · obtain ⟨_,_,_,_,_,returned,_⟩ := close_reply_frame inv mi step call who close (pipe (by simp [close]))
      rw [blocked] at returned
      contradiction
    · obtain ⟨_,returned,_⟩ := fork_completed inv mi step call who fork
      rw [blocked] at returned
      contradiction
    · exact .inr (.inl wait)
    · obtain ⟨_,returned⟩ := kill_reply_completed inv step call who kill
      rw [blocked] at returned
      contradiction
    · exact .inr (.inr sleep)
  · exact retry _ _ dec

/-- The history form consumed by `Cut.lowPagesClear_step` after supplying its reply frame. -/
def LowPagesClearStep : Prop :=
  ∀ {h s w d u es}, (∀ e ∈ h, MachineInv e.before) → Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es → ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none

/-- Successor control for a pipe read, wait4, or the initial clock_nanosleep reply.
A timer resume has its own complete control frame. -/
def CopyControlAt : Prop :=
  ∀ {h s w d u es c i q}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s d = .next u es → CallStep h ⟨s,d,u,es⟩ c i q → ¬Prepare h s →
    c.nr ∈ [0,61,230] → ¬TimerRetry ⟨s,d,u,es⟩ → Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u

/-- The post-call machine invariant supplies readable RET stack slots to the wrapper theorem. -/
def MachineInvStep : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es → MachineInv u

/-- For an observed launch return, the task and CPU frame and the absence of a prior
terminal pause reduce control to three memory facts. -/
theorem wrapper_machine_of_layout {h s w d u es c i q} (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (after : ParentAfter ⟨s,d,u,es⟩)
    (allowed : c.nr ∈ launchNumbers) (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (target : MachineInv u) (images : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u)
    (backing : Control.PrivateBacking u) (writes : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨t,en,saved,_,_⟩ := saved_of_call site cs.call cs.tid
  apply wrapper_return inv target after _ (wrapper_setup inv mi @machine step cs.call cs.tid)
    images backing (fun seen => (no_pause_at_wrapper inv mi @machine saved allowed seen).elim) writes
  rcases saved.saved with ph | ⟨_,ph⟩ <;> simp [Control.scrubContext,saved.found,ph,bind,Option.bind]

/-- The three copy-capable calls preserve successor control using their actual
native buffers, including the status word and the variable output-record read. -/
theorem copyControlAt_of (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (machineStep : MachineInvStep) (hidden : ChildStepHiddenParentFrame)
    (active : LaunchActive) (marker : MarkerReadSite) (output : OutputReadSite)
    (wait : WaitSite) (sleep : SleepSite) (spill : OutputSpill) : CopyControlAt := by
  intro h s w d u es c i q inv mi site step cs post num timer
  have machine {h s w} (inv : Invariant installed h s w) := (source inv).machine
  have allowed : c.nr ∈ launchNumbers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at num
    rcases num with rd | wt | sl <;> simp_all [launchNumbers]
  have pending : c.result = none → c.nr ∈ [0,1,61,230] := by
    intro _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at num ⊢
    rcases num with rd | wt | sl <;> simp_all
  have after := parentAfter_of_call inv mi step site cs.call cs.tid allowed
    (parent_call_selected inv mi step cs.call cs.tid) pending
  let src := source inv
  have iterator : LaunchReadWaitIterator := launchReadWaitIterator_of @machine hidden active marker output
  obtain ⟨images,backing,writes⟩ := copy_layout inv mi site step cs post num timer
    (launchReadSpan_of_spill @source spill) iterator marker output wait sleep src.extra.stop
    (Pid1Prov.sourceFrameArchive src) src.extra.transfers @machine hidden
  exact wrapper_machine_of_layout inv mi site step cs after allowed @machine (machineStep inv mi step)
    images backing writes

theorem wrapper_machine {h s w d u es c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (post : ¬Prepare h s) (after : ParentAfter ⟨s,d,u,es⟩)
    (number : c.nr ∈ [0,3,57,61,62,230]) (allowed : c.nr ∈ launchNumbers)
    (pipe : c.nr ∈ [0,3] → ∀ f, (Edge.mk s d u es).callFile c = some f → ∃ id, f.target = .pipe id)
    (retry : ∀ tid a, d = .resume tid a → c.nr ∈ [0,61,230]) (notTimer : ¬TimerRetry ⟨s,d,u,es⟩)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (target : MachineInv u)
    (copy : CopyControlAt) : Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases transfers : c.nr ∈ [0,61,230]
  · exact copy inv mi site step cs post transfers notTimer
  have storage : WrapperStorage h ⟨s,d,u,es⟩ := by
    rcases Contracts.Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · change d = .reply a at dec
      subst d
      simp only [List.mem_cons,List.not_mem_nil,or_false] at number transfers
      rcases number with read | close | fork | wait | kill | sleep
      · exact (transfers (.inl read)).elim
      · exact close_storage inv mi step cs.call cs.tid close (pipe (by simp [close]))
      · exact fork_storage inv mi step cs.call cs.tid fork
      · exact (transfers (.inr (.inl wait))).elim
      · exact kill_storage inv mi step cs.call cs.tid kill
      · exact (transfers (.inr (.inr sleep))).elim
    · exact (transfers (retry _ _ dec)).elim
  exact wrapper_machine_of_layout inv mi site step cs after allowed @machine target
    storage.images storage.backing storage.privateWrites

theorem passive_peer_rows {h s w d u es c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (how : PassiveCall c q) (iterator : LaunchReadWaitIterator)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (hidden : ChildStepHiddenParentFrame)
    (marker : MarkerReadSite) (output : OutputReadSite) (waitSite : WaitSite)
    (close : c.nr = 3 → PeerRows ⟨s,d,u,es⟩) : PeerRows ⟨s,d,u,es⟩ := by
  have read (nr : c.nr = 0) := read_peer_rows inv mi site step cs nr iterator marker output
  have sleep (nr : c.nr = 230) : PeerRows ⟨s,d,u,es⟩ := by
    rcases Contracts.Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · change d = .reply a at dec
      subst d
      exact (sleep_reply_rows inv mi step cs.call cs.tid nr).1
    · change d = .resume c.tid a at dec
      rw [cs.tid] at dec
      subst d
      obtain ⟨_,t,en,old,found,phase,num,_,_⟩ := Contracts.Attempt.call_resume rfl cs.call
      obtain ⟨timer,rfl⟩ := sleep_retry_reason @machine hidden inv found phase (num.symm.trans nr)
      obtain ⟨_,ev,_,tasks,groups⟩ := sleep_resume_frame inv mi found phase (num.symm.trans nr) step
      exact ⟨ev,tasks,fun p _ => groups p⟩
  have wait {tid} (nr : c.nr = 61) (child : q.child = some tid) (passive : PassiveWait c tid) :
      PeerRows ⟨s,d,u,es⟩ := by
    rcases Contracts.Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · change d = .reply a at dec
      subst d
      exact wait_reply_rows inv mi step cs nr child passive
    · change d = .resume c.tid a at dec
      rw [cs.tid] at dec
      subst d
      obtain ⟨_,t,en,old,found,phase,num,_,_⟩ := Contracts.Attempt.call_resume rfl cs.call
      obtain ⟨target,addr,usage,rfl⟩ := wait4_retry_reason @machine hidden inv found phase (num.symm.trans nr)
      exact wait_retry_rows inv step cs found phase child passive
  cases how with
  | close nr => exact close nr
  | sleep nr => exact sleep nr
  | readError nr _ _ => exact read nr
  | waitMismatch nr res child _ _ pos diff => exact wait nr child (.inr ⟨_,res,pos,diff⟩)
  | blocked missing nums =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
    rcases nums with zero | child | timer
    · exact read zero
    · obtain ⟨_,_,saved,_,_⟩ := saved_of_call site cs.call cs.tid
      obtain ⟨j,a,tid,active,born,_,_⟩ := waitSite inv (child ▸ saved)
      obtain ⟨_,rfl⟩ := Active.unique cs.active active
      exact wait child born (.inl missing)
    · exact sleep timer

/-- The slice-A transport for a passive monitor edit, applied to the caller's actual peer rows. -/
def PassiveAttempts : Prop :=
  ∀ {h w e c i q input edit}, CallSource h w e c i q → PassiveCall c q →
    RowUpdate h e i (PassiveEdit.apply edit) input → PeerRows e →
    AttemptRefinement installed (history (h ++ [e]))

theorem passiveAttempts : PassiveAttempts := by
  intro h w e c i q input edit src how update peers
  have classified : c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ (c.nr ≠ 0 ∨ ∀ n, c.result = some n → n < 0) := by
    cases how with
    | blocked result numbers =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers
      exact ⟨by omega,by omega,.inr (fun n actual => by simp [result] at actual)⟩
    | readError nr result negative =>
      exact ⟨by omega,by omega,.inr (fun _ actual => Option.some.inj (result.symm.trans actual) ▸ negative)⟩
    | close nr | sleep nr => exact ⟨by omega,by omega,.inl (by omega)⟩
    | waitMismatch nr _ _ _ _ _ _ => exact ⟨by omega,by omega,.inl (by omega)⟩
  apply attempts_of_call src.inv.endpoint.refined.attempts src.cs.call src.cs.tid classified.1 classified.2.1
    classified.2.2 peers.events peers.tasks peers.groups update.attempts
  cases edit with
  | same => exact kept_id
  | slept => exact kept_killSleep
  | cleanup => exact kept_cleanupNeeded

/-- Assembly from the site statements, monitor equations, four child transports, and the
individual kernel control and copy-out premises. -/
theorem postForkCalls_of_frames (active : LaunchActive) (numbers : PostForkNumbers) (forkSite : ForkSite)
    (closeSite : ParentCloseSite) (sleepSite : SleepSite) (waitSite : WaitSite)
    (markerSite : MarkerReadSite) (outputSite : OutputReadSite) (sampled : CloseSampled)
    (fork : ForkAttempts) (kill : KillAttempts) (wait : WaitAttempts) (read : SinkReadAttempts)
    (frames : ∀ {h s w}, Invariant installed h s w → Census.Prov.FrameArchive h ∧ CallSetup.PriorTransfers h)
    (archive : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) (lowPagesClear_step : LowPagesClearStep)
    (machineInv_step : MachineInvStep) (copy : CopyControlAt) :
    PostForkCalls := by
  intro h s w d u es c inv mi site step call who post
  let e : Edge := ⟨s,d,u,es⟩
  obtain ⟨task, entry, saved, _, _⟩ := saved_of_call (e := e) site call who
  obtain ⟨i,q,act⟩ := active inv saved
  have cs : CallStep h e c i q := ⟨call,who,act⟩
  obtain ⟨num, allowed, _, pipes⟩ := postFork_observation inv site cs post numbers closeSite markerSite outputSite
  have iter : LaunchReadWaitIterator := launchReadWaitIterator_of @archive hidden active markerSite outputSite
  have retry := retry_numbers @archive hidden inv mi cs.call cs.tid num
  have pending := pending_numbers inv mi step cs.call cs.tid num retry pipes
  have after := parentAfter_of_call inv mi step site call who (allowed c call)
    (parent_call_selected inv mi step call who) (fun miss => by
      have n := pending miss
      simp only [List.mem_cons,List.not_mem_nil,or_false] at n ⊢
      rcases n with a | b | c <;> simp_all)
  have control : WrapperFrame h e := by
    by_cases timer : TimerRetry e
    · exact (timer.frame inv mi step).1
    · have prior (z : Edge) (mem : z ∈ h) : MachineInv z.before := by
        obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
        exact ((frames inv).1 pre z tail split).1
      exact ⟨after, lowPagesClear_step prior inv mi step, wrapper_machine inv mi site step cs post after num
        (allowed c call) pipes retry timer @archive (machineInv_step inv mi step) copy⟩
  obtain ⟨quiet, log⟩ := quiet_of_decision inv mi step cs site num iter @archive hidden retry pipes
  have closing (nr : c.nr = 3) := close_properties inv mi step cs.call cs.tid nr retry
    (pipes (by simp [nr]))
  have src : CallSource h w e c i q := ⟨inv,mi,site,step,cs,post,quiet,log⟩
  have init : Pid1ProcessFacts u.external := by
    rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · change d = .reply a at dec
      subst d
      exact (Fields.Pid1.step_reply inv mi step).pid1Process
    · change d = .resume c.tid a at dec
      subst d
      exact (Fields.Pid1.step_resume inv mi step).pid1Process
  have copied (nr : c.nr = 61) := wait_status_at inv mi site call who nr (frames inv).1 (frames inv).2 control.machine.images init
  obtain ⟨f,input,update,account,close⟩ :=
    classify src numbers forkSite sleepSite waitSite markerSite outputSite sampled (fun nr {_} _ _ _ => copied nr) (readCopy_of_resume (readResumeCopy_of_iterator iter)) (monitorRows markerSite outputSite)
      pending
  refine launchCall_of_update inv site cs post numbers closeSite forkSite sleepSite waitSite markerSite outputSite
    quiet log control update ?_ (fun nr => (closing nr).2) ?_
  · intro number seen
    obtain ⟨rfl,rfl⟩ := close number seen
    have same : (monAt installed h).attempts.modify i id = (monAt installed h).attempts := by
      apply Array.toList_inj.mp
      simp
    exact ⟨update.session, update.active, update.attempts.trans same, update.truncateAttempted⟩
  · cases account with
    | fork nr res row => exact transported_row fork inv step cs nr res row update control.after
    | kill nr res row => exact transported_row kill inv step cs nr res row update control.after
    | wait nr res row => exact transported_row wait inv step cs nr res row update control.after
    | read nr res row => exact transported_row read inv step cs nr res row update control.after
    | passive edit how =>
      have peers := passive_peer_rows inv mi site step cs how iter @archive hidden markerSite outputSite waitSite
        (fun nr => (closing nr).1)
      exact ⟨passiveAttempts src how update peers, passive_lifetime src how peers control.after⟩

/-- The post-fork records from the B/C site and attempt transports, the shared
source invariants, the low-address cut and the output operand tracked by provenance. -/
theorem postForkCalls_of (active : LaunchActive) (numbers : PostForkNumbers) (forkSite : ForkSite)
    (closeSite : ParentCloseSite) (sleep : SleepSite) (waitSite : WaitSite)
    (marker : MarkerReadSite) (output : OutputReadSite) (sampled : CloseSampled)
    (fork : ForkAttempts) (kill : KillAttempts) (wait : WaitAttempts) (read : SinkReadAttempts)
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (hidden : ChildStepHiddenParentFrame) (lowPagesClear_step : LowPagesClearStep)
    (machineStep : MachineInvStep) (spill : OutputSpill) : PostForkCalls := by
  apply postForkCalls_of_frames active numbers forkSite closeSite sleep waitSite marker output sampled
    fork kill wait read (fun inv => ⟨Pid1Prov.sourceFrameArchive (source inv),(source inv).extra.transfers⟩)
    (fun inv => (source inv).machine) hidden lowPagesClear_step machineStep
  exact copyControlAt_of @source machineStep hidden active marker output waitSite sleep spill

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
