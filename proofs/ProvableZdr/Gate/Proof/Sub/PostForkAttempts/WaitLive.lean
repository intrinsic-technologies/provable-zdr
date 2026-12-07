import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.CallLifetime
import ProvableZdr.Gate.Contracts.Attempt.Derive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Pid1OpenSites.Launch HandlerWalks

open Lean in
local macro "waitP%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers
    (`ProvableZdr.Gate.Proof.Sub.HandlerWalks ++ n.getId)))

private abbrev LiveGroups (k : KernelData) : Prop :=
  ∀ id g, k.process? id = some g → g.exitStatus.isSome = true → False

/-- The process domain has at most two members. When this child is live, neither it nor
the namespace-init group can be a zombie for the wait scan to reap. -/
private theorem liveGroups {h s w} (inv : Invariant installed h s w) {tid : Tid}
    (other : tid.toProcessId ≠ .namespaceInit)
    (live : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive) tid s = true) :
    LiveGroups s.external := by
  rw [Attempt.stillAlive_def] at live
  cases found : s.external.process? tid.toProcessId with
  | none => simp [found] at live
  | some child =>
    simp only [found,Option.any_some,Bool.and_eq_true] at live
    have domain := inv.endpoint.refined.lifetime.domain
    have tracked := (domain.group _ (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other
    intro id g atG dead
    rcases domain.group id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atG)) with rfl | childId
    · obtain ⟨_,atP,_,alive,_⟩ := inv.endpoint.pid1Process.group
      cases Option.some.inj (atG.symm.trans atP)
      simp [Process.exitStatus,alive] at dead
    · have eq := Option.some.inj (childId.trans tracked.symm)
      subst id
      cases Option.some.inj (atG.symm.trans found)
      simp_all

private theorem waitReplyLive {h s w u es c i q a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (cs : CallStep h ⟨s,.reply a,u,es⟩ c i q)
    (nr : c.nr = 61) (alive : LiveGroups s.external) : PeerRows ⟨s,.reply a,u,es⟩ := by
  obtain ⟨p,hit,num,_,_⟩ := Attempt.call_reply rfl cs.call
  revert p hit num
  rw [cs.tid]
  intro p hit num _
  obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec hit (mi.seccomp _ _ (Attempt.ref_task p).1) step
  have quiet (t) (row : r.kernel.task? pid1 = some t) := (Fields.Pid1.replyHandler inv mi p hit dispatch).1.quiet.not_pending row
  rw [BitVec.eq_of_toNat_eq (num.symm.trans nr) (y := (61 : BitVec 64))] at dispatch
  have effect := (waitP% wait_dispatch) p.selected inv.endpoint.noKvm dispatch
  have peers := (waitP% WaitEffect.rows) effect
  have kept := peers.resolve_right fun ⟨id,g,found,dead,_⟩ => alive id g found dead
  have rows := kept.trans (kernelPeers_of_completion ((waitP% WaitEffect.shape) effect) quiet finish)
  exact ⟨Reply.wait_reply_events inv dispatch finish,rows.tasks,rows.groups⟩

private theorem waitRetryLive {h s w u es a t en target addr usage}
    (inv : Invariant installed h s w) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked en (.child target addr usage)) (alive : LiveGroups s.external) :
    PeerRows ⟨s,.resume pid1 a,u,es⟩ := by
  obtain ⟨r,run,_⟩ := Attempt.resume_step_run step
  obtain ⟨post,events⟩ := Reply.accepted_resume run step
  obtain ⟨outer,last,_,grew,empty,took,ev,log,sweep⟩ := resume_envelope run
  have before := grew.quiet
  have row : outer.kernel.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  have off := pid1_resume_off_cpu found phase step
  obtain @⟨start,mid,out,committed,notes,kernel,first,body,record,release,append⟩ := regular_trace
    row phase (before.current ▸ off) (inv.endpoint.pid1Quiet.not_pending found) (op := Wait4.resume target addr usage)
    rfl trivial (fun ran => wait_resume_shape _ _ _ ran) took
  have selected : start.kernel.current = some pid1 := kernel ▸ rfl
  have initial : KernelPeers s.external start.kernel := by
    rw [kernel]
    have base : KernelPeers s.external outer.kernel := KernelPeers.of_tables before.tasks before.processes
    refine ⟨fun t off => ?_,base.groups⟩
    unfold Resume.started
    rw [task?_setTask,ite_eq_right (Ne.symm off)]
    exact base.tasks t off
  have groups (p : ProcessId) : start.kernel.process? p = s.external.process? p := by
    rw [kernel]; change outer.kernel.process? p = _; simp only [KernelData.process?,before.processes]
  have clean : VM.NoKvm outer.kernel := grew.induct_state (A := VM.NoKvm) inv.endpoint.noKvm
    (by intro k id n m reg hit old; unfold StackGrowth.grow; split <;> exact ⟨old.files,old.vms⟩)
  have startClean : VM.NoKvm start.kernel := kernel ▸ (show VM.NoKvm (Resume.started outer.kernel pid1 t en) from
    ⟨clean.files,clean.vms⟩)
  have effect := (waitP% scan_effect) selected (show ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
    target addr usage false).run start = .ok (out,mid) from body)
  have midSel := ((waitP% WaitEffect.current) effect).trans selected
  have midClean := ((waitP% WaitEffect.clean) effect) startClean
  let final := {committed with current := Resume.restoredSelection outer.kernel committed out}
  have same : last.kernel = final := (Prod.mk.inj (Except.ok.inj release)).1.symm
  have finalClean : VM.NoKvm final := by cases record <;> exact ⟨midClean.files,midClean.vms⟩
  have endKernel : u.external = final := post.trans ((sweep (same ▸ finalClean)).trans same)
  have rows := (waitP% WaitEffect.rows) effect
  have kept := rows.resolve_right fun ⟨id,g,found,dead,_⟩ => alive id g (groups id ▸ found) dead
  have peers := initial.trans kept
  have finalRows : KernelPeers s.external committed := by
    cases record with
    | returns id b v sel got =>
      cases Option.some.inj (sel.symm.trans midSel)
      exact peers.setTask _
    | blocked => exact peers
    | exits => exact peers
  have lastRows : KernelPeers s.external u.external := endKernel ▸ ⟨finalRows.tasks,finalRows.groups⟩
  exact ⟨(child_retry_quiet inv found phase step).1,lastRows.tasks,lastRows.groups⟩

theorem waitCut {h s w d u es c i q} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (cs : CallStep h ⟨s,d,u,es⟩ c i q) (nr : c.nr = 61) {tid : Tid} (lo : 1 < tid.val) (xs : List Edge) :
    deadlinePrefix tid (xs ++ [⟨s,d,u,es⟩]) = deadlinePrefix tid xs := by
  let e : Edge := ⟨s,d,u,es⟩
  have noKill : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr ≠ 62 := by
    intro c' seen _
    cases Option.some.inj (cs.call.symm.trans seen); omega
  by_cases live : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive) tid s = true
  · have off : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
    have diff : tid.toProcessId ≠ .namespaceInit := by
      intro eq; have one : tid.val = 1 := congrArg ProcessId.val eq; omega
    have alive := liveGroups inv diff live
    have peers : PeerRows e := by
      rcases Attempt.call_cases cs.call with ⟨a,dec,_⟩ | ⟨a,dec⟩
      · change d = .reply a at dec
        subst d; exact waitReplyLive inv src.machine step cs nr alive
      · change d = .resume c.tid a at dec
        rw [cs.tid] at dec; subst d
        obtain ⟨_,t,en,reason,found,phase,number,_,_⟩ := Attempt.call_resume rfl cs.call
        have num : Engine.syscallNumber en.context = 61 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
        obtain ⟨target,addr,usage,rfl⟩ := src.extra.stop.child_of_blocked_wait4 found phase num
        exact waitRetryLive inv step found phase alive
    exact (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.deadline_quiet)
      xs tid noKill peers.events (peers.tasks _ off) (peers.groups _ diff)
  · unfold deadlinePrefix
    apply (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.cut_append) (xs := xs) (e := e)
    · change (!e.call.any _) = true
      simp [show e.call = some c from cs.call, nr]
    · change (!(privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill) tid e) = true
      rw [Attempt.deliveredKill_def]
      simp [show (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive) tid e.before = false from Bool.eq_false_iff.mpr live]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
