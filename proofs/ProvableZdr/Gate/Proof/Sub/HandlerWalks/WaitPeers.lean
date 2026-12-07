import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PeerKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.QuietResume

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Pid1OpenSites.Launch

/-- The two possible words returned after a reap, including a failed copy of the status or rusage. -/
private def ReapReturn (id : ProcessId) (out : Syscalls.Outcome) :=
  out = .returns (BitVec.ofNat 64 id.val) ∨ out = .returns Errno.EFAULT.result

private structure WaitEffect (k u : KernelData) (out : Syscalls.Outcome) : Prop where
  shape : Sink.ReturnedOrBlocked out
  current : u.current = k.current
  clean : VM.NoKvm k → VM.NoKvm u
  rows : KernelPeers k u ∨ ∃ id g, k.process? id = some g ∧ g.exitStatus.isSome = true ∧ ReapReturn id out

private theorem unchanged {k : KernelData} (v : BitVec 64) : WaitEffect k k (.returns v) :=
  ⟨.inl ⟨_,rfl⟩,rfl,id,.inl (KernelPeers.of_tables rfl rfl)⟩

private theorem parked {ctx last : Context} {reason out} (selected : ctx.kernel.current = some pid1)
    (ran : (block reason).run ctx = .ok (out,last)) : WaitEffect ctx.kernel last.kernel out := by
  obtain ⟨rfl,tid,t,en,cur,_,_,eq⟩ := Attempt.block_run_frame ran
  cases Option.some.inj (cur.symm.trans selected)
  rw [eq]
  exact ⟨.inr rfl,rfl,fun clean => ⟨clean.files,clean.vms⟩,.inl ((KernelPeers.of_tables rfl rfl).setTask _)⟩

private theorem scan_effect {ctx last : Context} {target status usage out nohang}
    (selected : ctx.kernel.current = some pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run ctx = .ok (out,last)) : WaitEffect ctx.kernel last.kernel out := by
  rw [Attempt.doWait_def] at ran
  obtain ⟨caller,c,read,tail⟩ := Attempt.run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl,callerRow⟩ := Attempt.getCurrentTask_run read
  have body := Transfers.run_get_bind tail
  dsimp only at body
  split at body
  · cases target <;> dsimp only at body <;> repeat' first
      | (obtain ⟨rfl,rfl⟩ := Attempt.pure_run body; exact unchanged _)
      | exact parked selected body
      | split at body
  · rename_i first rest scan
    obtain ⟨⟨pid,zombie,code⟩,c1,pick,body⟩ := Attempt.run_bind_ok body
    have mem := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessWaitScan ProvableZdr.Gate.Proof.Procs.WaitCall.select_member) pick
    rw [← scan] at mem
    obtain ⟨⟨id,g⟩,member,statusEq⟩ := List.mem_filterMap.mp mem
    obtain ⟨inside,parent⟩ := List.mem_filter.mp member
    obtain ⟨exitCode,died,eq⟩ := Option.map_eq_some_iff.mp statusEq
    cases eq
    have found := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessWaitScan ProvableZdr.Gate.Proof.Procs.WaitCall.candidate_row)
      (k := c.kernel) (target := target) inside
    obtain ⟨own,_,_,body⟩ := Attempt.run_bind_ok body
    dsimp only at body
    split at body
    · obtain ⟨_,_,bad,_⟩ := Attempt.run_bind_ok body; cases bad
    · obtain ⟨_,base,set,body⟩ := Attempt.run_bind_ok body
      have changed := Attempt.setKernel_run set
      have finish {m : Context} {bytes : List UInt8} (before : Procs.MemoryFrame base.kernel m.kernel)
          (tail : (if usage != 0 then do
              unless ← writeUserBytes usage bytes (checkFullRange := true) do return .returns Errno.EFAULT.result
              pure (.returns (BitVec.ofNat 64 id.val))
            else pure (.returns (BitVec.ofNat 64 id.val)) : SysM Syscalls.Outcome).run m = .ok (out,last)) :
          ReapReturn id out ∧ Procs.MemoryFrame base.kernel last.kernel := by
        split at tail
        · obtain ⟨ok,_,copy,tail⟩ := Attempt.run_bind_ok (a := writeUserBytes usage bytes true) tail
          cases ok <;> cases tail <;> exact ⟨by first | left; rfl | right; rfl,before.trans (Procs.MemoryFrame.write copy)⟩
        · cases tail; exact ⟨.inl rfl,before⟩
      have result : ReapReturn id out ∧ Procs.MemoryFrame base.kernel last.kernel := by
        split at body
        · obtain ⟨word,m,statusRun,body⟩ := Attempt.run_bind_ok body
          have same := (Attempt.statusWord_spec statusRun).1
          obtain ⟨ok,_,copied,body⟩ := Attempt.run_bind_ok body
          have stored := Procs.MemoryFrame.scalar copied
          rw [same] at stored
          split at body
          · cases body; exact ⟨.inr rfl,stored⟩
          · exact finish stored body
        · exact finish (.refl _) body
      obtain ⟨returned,memory⟩ := result
      rw [changed] at memory
      have frame {k u : KernelData} (mem : Procs.MemoryFrame k u) :
          u.current = k.current ∧ (VM.NoKvm k → VM.NoKvm u) := by
        cases mem; exact ⟨rfl,fun clean => ⟨clean.files,clean.vms⟩⟩
      obtain ⟨cur,clean⟩ := frame memory
      refine ⟨?_,cur.trans rfl,fun safe => clean ⟨safe.files,safe.vms⟩,.inr ⟨_,_,found,by simp [died],returned⟩⟩
      rcases returned with rfl | rfl <;> exact .inl ⟨_,rfl⟩

private theorem wait_execute {ctx last : Context} (raw : RawArguments) {out}
    (selected : ctx.kernel.current = some pid1)
    (ran : (Wait4.execute raw).run ctx = .ok (out,last)) : WaitEffect ctx.kernel last.kernel out := by
  unfold Wait4.execute at ran
  repeat' (try dsimp only at ran) <;> (try simp only [pure_bind] at ran) <;> first
    | with_reducible exact scan_effect selected ran
    | (obtain ⟨rfl,rfl⟩ := Attempt.pure_run ran; exact unchanged _)
    | (cases ran; done)
    | split at ran

/-- A wait that parked or returned a nonnegative word different from its target. -/
def PassiveWait (c : Call) (tid : Tid) :=
  c.result = none ∨ ∃ n, c.result = some n ∧ 0 ≤ n ∧ n ≠ Int.ofNat tid.val

private theorem rows_of_wait {h w s e c i q tid} {k u : KernelData} {out}
    (inv : Invariant installed h s w) (cs : CallStep h e c i q) (child : q.child = some tid)
    (passive : PassiveWait c tid) (effect : WaitEffect k u out)
    (groups : ∀ p, k.process? p = s.external.process? p)
    (word : ∀ v, out = .returns v → Errno.restartCode? v = none → c.result = some v.toInt) :
    KernelPeers k u := by
  rcases effect.rows with kept | ⟨id,g,atGroup,dead,reaped⟩
  · exact kept
  have old := (groups id).symm.trans atGroup
  have notInit : id ≠ .namespaceInit := by
    rintro rfl
    obtain ⟨p,root,_,live,_⟩ := inv.endpoint.pid1Process.group
    cases Option.some.inj (old.symm.trans root)
    simp [Process.exitStatus,live] at dead
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some old)
  have tracked := (inv.endpoint.refined.lifetime.domain.group id member).resolve_left notInit
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at tracked
  simp only [Launch.activeChild,cs.active.1,Option.bind_some,cs.active.2,child] at tracked
  split at tracked <;> try contradiction
  have eq : id = tid.toProcessId := Option.some.inj tracked
  cases eq
  have small := ((inv.endpoint.refined.attempts.processes i q cs.active.2).child tid child).2.1
  have limit : tid.val < 2^22 := small
  have signed : (BitVec.ofNat 64 tid.val).toInt = Int.ofNat tid.val := by
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    rfl
  rcases reaped with ok | fault
  · have normal : Errno.restartCode? (BitVec.ofNat 64 tid.val) = none := by
      apply List.find?_eq_none.mpr
      intro err mem eqv
      have neg : Errno.restartCodes.all (fun err => decide (err.result.toInt < 0)) = true := by decide +kernel
      have lt := of_decide_eq_true (List.all_eq_true.mp neg err mem)
      have eq := congrArg BitVec.toInt (beq_iff_eq.mp eqv)
      have nonneg : 0 ≤ (BitVec.ofNat 64 tid.val).toInt := signed ▸ Int.natCast_nonneg _
      change err.result.toInt = (BitVec.ofNat 64 tid.val).toInt at eq
      omega
    have seen : c.result = some (BitVec.ofNat 64 tid.val).toInt := word _ ok normal
    rw [signed] at seen
    rcases passive with missing | ⟨n,res,_,other⟩
    · rw [missing] at seen; contradiction
    · exact (other (Option.some.inj (res.symm.trans seen))).elim
  · have seen := word _ fault rfl
    rcases passive with missing | ⟨n,res,pos,_⟩
    · rw [missing] at seen; contradiction
    · have eq := Option.some.inj (res.symm.trans seen)
      have bad : Errno.EFAULT.result.toInt < 0 := by decide
      omega

private theorem wait_dispatch {k : KernelData} {answers raw cpu r}
    (current : k.current = some pid1) (clean : VM.NoKvm k)
    (dispatch : Syscalls.execute k 61 raw answers cpu = .ok r) : WaitEffect k r.kernel r.outcome := by
  have route : catalog.lookup 61 = some (fun a => growingStacks (Wait4.execute a)) := rfl
  obtain ⟨last,body,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  have effect := KernelFrame.stack_retries (ctx := ⟨k,answers,[],none,cpu⟩)
    (Q := fun out u => WaitEffect k u out) (by
      intro c mid out grew ran
      have before := grew.quiet
      have result := wait_execute raw (before.current.trans current) ran
      have clean' (ok : VM.NoKvm k) : VM.NoKvm c.kernel := grew.induct_state (A := VM.NoKvm) ok (by
        intro k id n m reg hit old; unfold StackGrowth.grow; split <;> exact ⟨old.files,old.vms⟩)
      refine ⟨result.shape,result.current.trans before.current,fun ok => result.clean (clean' ok),?_⟩
      rcases result.rows with kept | ⟨id,g,found,dead,value⟩
      · exact .inl ((KernelPeers.of_tables before.tasks before.processes).trans kept)
      · exact .inr ⟨id,g,by simpa only [KernelData.process?,before.processes] using found,dead,value⟩) body
  rw [release (effect.clean clean)]
  exact effect

theorem wait_reply_rows {h s w u es c i q tid a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (cs : CallStep h ⟨s,.reply a,u,es⟩ c i q)
    (nr : c.nr = 61) (child : q.child = some tid) (passive : PassiveWait c tid) :
    PeerRows ⟨s,.reply a,u,es⟩ := by
  obtain ⟨p,hit,num,_,_⟩ := Attempt.call_reply rfl cs.call
  revert p hit num
  rw [cs.tid]
  intro p hit num _
  obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec hit (mi.seccomp _ _ (Attempt.ref_task p).1) step
  have quiet (t) (row : r.kernel.task? pid1 = some t) := (Fields.Pid1.replyHandler inv mi p hit dispatch).1.quiet.not_pending row
  rw [BitVec.eq_of_toNat_eq (num.symm.trans nr) (y := (61 : BitVec 64))] at dispatch
  have effect := wait_dispatch p.selected inv.endpoint.noKvm dispatch
  have peers := rows_of_wait inv cs child passive effect (fun _ => rfl) (by
    intro v ret _
    obtain ⟨user,rax,_⟩ := Cleanup.completed_reply_value ret quiet finish
    exact Cleanup.observed_completed_result cs.call (cs.tid ▸ user) rax)
  have rows := peers.trans (kernelPeers_of_completion effect.shape quiet finish)
  exact ⟨Reply.wait_reply_events inv dispatch finish,rows.tasks,rows.groups⟩

/-- A child wait retry restores the prior selection, and releases no open description.
A passive retry cannot have taken the reap branch of the wait scan. -/
theorem wait_retry_rows {h s w u es a c i q tid t en target addr usage}
    (inv : Invariant installed h s w) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (cs : CallStep h ⟨s,.resume pid1 a,u,es⟩ c i q) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked en (.child target addr usage)) (child : q.child = some tid)
    (passive : PassiveWait c tid) : PeerRows ⟨s,.resume pid1 a,u,es⟩ := by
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
  have effect := scan_effect selected (show ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
    target addr usage false).run start = .ok (out,mid) from body)
  have midSel := effect.current.trans selected
  have midClean := effect.clean startClean
  let final := {committed with current := Resume.restoredSelection outer.kernel committed out}
  have same : last.kernel = final := (Prod.mk.inj (Except.ok.inj release)).1.symm
  have finalClean : VM.NoKvm final := by cases record <;> exact ⟨midClean.files,midClean.vms⟩
  have endKernel : u.external = final := post.trans ((sweep (same ▸ finalClean)).trans same)
  obtain ⟨_,_,_,_,_,_,_,_,value⟩ := Attempt.call_resume rfl cs.call
  have rawValue : ∀ v, out = .returns v → Errno.restartCode? v = none → c.result = some v.toInt := by
    intro v ret normal
    subst out
    cases record with
    | returns id b _ sel got =>
      cases Option.some.inj (sel.symm.trans midSel)
      have row : u.external.task? pid1 = some (Resume.returnedTask b en (.child target addr usage) v) := by
        rw [endKernel]; exact (task?_setTask _ _ _ _).trans (ite_eq_left rfl)
      simpa [Attempt.callValue,row,Resume.returnedTask,normal,SyscallEntry.complete,Machine.ThreadContext.set,
        Machine.ThreadContext.get] using value
  have peers := initial.trans (rows_of_wait inv cs child passive effect groups rawValue)
  have finalRows : KernelPeers s.external committed := by
    cases record with
    | returns id b v sel got =>
      cases Option.some.inj (sel.symm.trans midSel)
      exact peers.setTask _
    | blocked => exact peers
    | exits => exact peers
  have lastRows : KernelPeers s.external u.external := endKernel ▸ ⟨finalRows.tasks,finalRows.groups⟩
  exact ⟨(child_retry_quiet inv found phase step).1,lastRows.tasks,lastRows.groups⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
