import ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawExec
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryPending
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private def Pending (k : KernelData) (e : SyscallEntry) : Prop :=
  ∃ t, k.task? pid1 = some t ∧ t.phase = .syscall e

private def Selected (k : KernelData) : Prop := ∀ e, Pending k e → k.current = some pid1

private theorem before {k u e} (frame : ChildKept k u) : Pending u e → Pending k e := by
  rintro ⟨t,found,phase⟩
  obtain ⟨b,row,kept⟩ := frame.tasks pid1 t found
  exact ⟨b,row,kept.2.2.1 e phase⟩

private theorem before_phase {k u e} (frame : ParentRaw.PhaseEq k u) : Pending u e → Pending k e := by
  rintro ⟨t,found,phase⟩
  exact Option.map_eq_some_iff.mp (frame.symm.trans (by simp [found,phase]))

private theorem before_handler {k u e} (frame : ChildReplied k u) : Pending u e → Pending k e := by
  rintro ⟨t,found,phase⟩
  obtain ⟨b,row,_,_,calls,_⟩ := frame.tasks pid1 t found
  exact ⟨b,row,(calls e phase).1⟩

private theorem before_exit {k u e} (frame : Departs k u) : Pending u e → Pending k e := by
  rintro ⟨t,found,phase⟩
  obtain ⟨b,row,_,_,_,calls,_⟩ := frame.tasks pid1 t found
  exact ⟨b,row,(calls e phase).1⟩

private theorem run {s u i es} (mi : MachineInv s) (prior : Selected s.external)
    (edge : Engine.step P s (.run i) = .next u es) : Selected u.external := by
  intro e pending
  let R := fun (k v : KernelData) => ∀ e, Pending v e → v.current = some pid1 ∨ Pending k e
  have reject (was : Pending s.external e) : False := by
    obtain ⟨t,row,phase⟩ := was
    rw [VM.engine_run_pending i (prior e ⟨t,row,phase⟩) row phase] at edge
    contradiction
  have history := Files.run_relation_or_trapped R
    (fun inp user result en h => .inr (before (ChildKept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inp user result) h))
    (fun {k v id} user entry prev en h => by
      by_cases parent : id = pid1
      · exact .inl (parent ▸ user.selected)
      · obtain ⟨t,row,ph⟩ := h
        rw [task?_setTask,ite_eq_right parent] at row
        exact prev en ⟨t,row,ph⟩) edge
  rcases history with kept | ⟨tid,user,mid,trap,ref,_,_,ran,_,_,delivered⟩
  · exact (kept e pending).resolve_right reject
  · obtain ⟨root,groups,threads⟩ := Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
      i user (.inr (.inr ⟨trap,ran⟩))
    have trapped : ChildKept mid.external u.external := by
      apply ChildKept.trapped_default ref (root.trans mi.pid1.pid1Process.rootNamespace) _ _ delivered
      · obtain ⟨t,found,group,_,_⟩ := mi.pid1.pid1Process.task
        apply Option.map_eq_some_iff.mp
        rw [threads,found,Option.map_some,group]
      · intro p found sig
        have pre : s.external.process? ref.task.process = some p := by simpa only [KernelData.process?,groups] using found
        rcases mi.defaultActions _ _ pre sig with default | ignored
        · simp [Engine.forcedHandler,default]
        · simp [Engine.forcedHandler,ignored]
    exact (reject (before (ChildKept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i user
      (.inr (.inr ⟨trap,ran⟩))) (before trapped pending))).elim

private theorem parent_blocked {s u es} {r : Syscalls.Result} {e}
    (empty : r.kernel.pendingExecs.isEmpty = true) (out : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : ¬Pending u.external e := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out,
    Std.TreeMap.contains_of_isEmpty (a := pid1) empty, Bool.false_and, Bool.false_eq_true, ite_false] at done_
  split at done_ <;> try contradiction
  split at done_ <;> try contradiction
  rename_i _ _ _ _ was
  split at done_ <;> try contradiction
  cases done_
  rintro ⟨t,row,ph⟩
  change (r.kernel.modifyTask pid1 Rseq.scheduleRefresh).task? pid1 = some t at row
  simp only [task?_modifyTask,ite_true] at row
  obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp row
  cases Option.some.inj (was.symm.trans found)
  cases ph

/-- A normal return restores a user task before delivery. The saved-phase frame for
delivery therefore excludes a syscall entry in the successor. -/
private theorem parent_returned {s u es v e} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns v) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    ¬Pending u.external e := by
  rintro ⟨t,found,phase⟩
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
  all_goals try (exfalso; revert step; (repeat' split) <;> simp; done)
  cases pending : r.kernel.pendingSyscall? pid1 with
  | none => simp [pending] at step
  | some c =>
    simp only [pending] at step
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c (Engine.returnFromSyscall c.entry v)
    obtain ⟨prev,was,kept⟩ := (Coverage.Kept.default_delivery live step).saved t found
    change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = some prev at was
    rw [task?_setTask,ite_eq_left rfl,Option.some.injEq] at was
    subst prev
    rcases (show Coverage.Carries t.phase e from .inl phase).of_kept kept with h | ⟨_,h⟩ | ⟨_,h⟩ <;> cases h

private theorem parent_exited {s u es e} {r : Syscalls.Result} (out : r.outcome = .exits)
    (step : Engine.completeSyscall P s pid1 r = .next u es) : ¬Pending u.external e := by
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i accepted
  cases step
  rintro ⟨t,found,phase⟩
  simp [found,Task.exitWork,phase] at accepted

private theorem reply {s u a es} (mi : MachineInv s)
    (prior : Selected s.external) (edge : Engine.step P s (.reply a) = .next u es) : Selected u.external := by
  intro e pending
  cases KernelFrame.reply mi edge with
  | @syscall tid call r atCall ran done_ _ _ ready noRestore noExec common _ _ _ _ _ _ _ _ _ group after =>
    by_cases parent : tid = pid1
    · subst tid
      obtain ⟨task,found,phase⟩ := pending
      cases out : r.outcome with
      | returns v => exact (parent_returned ready out done_ ⟨task,found,phase⟩).elim
      | exits => exact (parent_exited out done_ ⟨task,found,phase⟩).elim
      | executes ip sp => exact (noExec rfl ip sp out).elim
      | restores ctx fp => exact (noRestore ctx fp out).elim
      | blocked =>
        obtain ⟨_,row,ph⟩ := pendingSyscall_lookup call
        obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row ph
        rcases (privconst% ProvableZdr.Gate.Proof.Machine.BlockedReply ProvableZdr.Gate.Proof.BlockEntry.dispatch_cases)
            _ regs.1.allowed with number | ⟨f,lookup⟩
        · have closed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by
            rcases number with n | n | n | n | n | n | n | n <;> rw [n] <;> decide
          exact (parent_blocked ((common closed).replied.files.execs mi.childCalls.gate.noExec)
            out done_ ⟨task,found,phase⟩).elim
        · obtain ⟨_,_,_,_,_,returned,_,_⟩ := Files.dispatch_return lookup ran
          cases out.symm.trans returned
    · have raw := before after.child pending
      have reject (old : Pending s.external e) : False := parent (Option.some.inj (call.selected.symm.trans (prior e old)))
      have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
          n ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302] ∨ n ∈ closedReplyNumbers ∨ n = 59 ∨ n = 231 := by decide
      rcases census _ (mi.childCalls.pending_number parent call) with ordinary | closed | exec | stop
      · exact (reject (before_phase (ParentRaw.ordinary mi call parent ordinary ran) raw)).elim
      · exact (reject (before_handler (common closed).replied raw)).elim
      · exact (reject (before_phase (ParentRaw.execve mi call parent (BitVec.eq_of_toNat_eq exec) ran) raw)).elim
      · exact (reject (before_exit (group (BitVec.eq_of_toNat_eq stop)) raw)).elim
  | @exit tid task work r cur found phase ran done_ stage _ _ _ _ _ after =>
    have old := before_exit stage (before after.child pending)
    have same := Option.some.inj (cur.symm.trans (prior e old))
    subst tid
    obtain ⟨b,row,ph⟩ := old
    cases Option.some.inj (row.symm.trans found)
    cases ph.symm.trans phase
  | @start tid task ctx addr r cur row phase ran done_ _ _ _ tasks _ _ _ _ =>
    obtain ⟨_, live⟩ := (Walk.run_action (Walk.cloneStart addr) ran).started tid
    have ready := live (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    obtain ⟨b,found,ph⟩ := before (ChildKept.default_delivery ready done_) pending
    change (r.kernel.modifyTask tid _).task? pid1 = some b at found
    rw [task?_modifyTask] at found
    split at found
    · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp found
      cases ph
    · rename_i away
      have root := prior e ⟨b, by simpa only [KernelData.task?,tasks] using found,ph⟩
      exact (away (Option.some.inj (cur.symm.trans root))).elim

private theorem step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (prior : Selected s.external) (edge : Engine.step P s d = .next u es) : Selected u.external := by
  cases d with
  | run i => exact run mi prior edge
  | reply a => exact reply mi prior edge
  | schedule tid =>
    intro e now
    obtain ⟨b,row,ph⟩ := before (KernelFrame.schedule mi edge).tasks now
    exact (CallSetup.pending_nonreply_frame (d := .schedule tid) (prior e ⟨b,row,ph⟩) row ph (fun _ => nofun) edge).1
  | resume tid a =>
    rintro e ⟨t,found,phase⟩
    by_cases same : tid = pid1
    · subst tid; exact (CallDescriptors.parent_retry_no_pending mi edge found phase).elim
    obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume mi edge).trace
    obtain ⟨b,row,kept⟩ := history.others pid1 t (Ne.symm same) found
    have ph := kept.2.2.1 e phase
    exact (CallSetup.pending_nonreply_frame (d := .resume tid a) (prior e ⟨b,row,ph⟩) row ph (fun _ => nofun) edge).1
  | network id event =>
    rintro e ⟨t,found,ph⟩
    obtain ⟨tables,_,_,cpu,_⟩ := network_child_tables edge
    exact cpu.trans (prior e ⟨t, by simpa only [KernelData.task?, tables] using found, ph⟩)
  | trigger id a => exact (Pid1Phase.trigger inv mi edge).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi edge).elim

/-- A pending PID-1 syscall is selected throughout the interval from issue to its reply. -/
theorem of_prefix {h s w} (inv : Invariant installed h s w) (machines : ∀ x ∈ h, MachineInv x.before)
    {task : Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) : s.external.current = some pid1 := by
  have walk {hist last} (reached : Reached installed hist last)
      (frames : ∀ e ∈ hist, Selected e.before.external → Selected e.after.external) : Selected last.external := by
    induction reached with
    | boot _ loaded =>
      obtain ⟨_,b,hit,user⟩ := boot_pid1_process loaded
      rintro e ⟨t,row,ph⟩
      cases Option.some.inj (hit.symm.trans row)
      cases user.symm.trans ph
    | @snoc g k d v events _ _ ih =>
      exact frames ⟨k,d,v,events⟩ (by simp) (ih (fun x mem => frames x (List.mem_append_left _ mem)))
  apply walk inv.reached _ entry ⟨task,found,phase⟩
  intro x mem
  obtain ⟨i,idx⟩ := List.getElem?_of_mem mem
  obtain ⟨_,old⟩ := inv.prefix i x idx
  exact fun sel => step old (machines x mem) sel (reached_edge_step inv.reached mem)

end ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
