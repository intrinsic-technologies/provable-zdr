import ProvableZdr.Gate.Contracts.Wire.ReadDispatch
import ProvableZdr.Gate.Contracts.Wire.ReadReturnMemory
import ProvableZdr.Gate.Proof.ReadOutcome

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem block_observed {s u : KernelState} {r : Result} {t en w es}
    (out : r.outcome = .blocked) (found : r.kernel.task? pid1 = some t)
    (phase : t.phase = .blocked en w) (step : Engine.completeSyscall P s pid1 r = .next u es) :
    (u.external.task? pid1).map Task.phase = some (.blocked en w) ∧ es = r.events := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step
    exact ⟨congrArg (Option.map Task.phase) found |>.trans (congrArg some phase),rfl⟩
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    refine ⟨?_,rfl⟩
    change ((Rseq.scheduleRefreshFor r.kernel pid1).task? pid1).map Task.phase = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,found,Rseq.scheduleRefresh,phase]

/-- Every accepted initial read reply is silent. It either returns an observed
signed count within the request, or saves this syscall entry and scalar buffer
in PID 1's blocked task as observed in the successor state. -/
theorem read_site_reply_checked {h s w answers u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,.reply answers,u,es⟩ c ∧ es = [] ∧ ((∃ en wait, c.result = none ∧ c.args = Engine.syscallArguments en.context ∧
      CheckedReadWait (Syscalls.Files.Read.Arguments.decode c.args) wait ∧
      (u.external.task? pid1).map Task.phase = some (.blocked en wait)) ∨
      ∃ n, c.result = some n ∧ n.toNat ≤ c.args.arg3.toNat) := by
  obtain ⟨r,_,finish,silent,bound,effect,back⟩ := read_site_dispatch_checked inv site step call pid nr
  obtain ⟨ref,_,_,args,observe⟩ := Attempt.call_reply rfl call
  have current := ref.selected.trans (congrArg some pid)
  cases how : r.outcome with
  | returns v =>
    rw [how] at effect bound
    obtain ⟨tasks⟩ := effect
    obtain ⟨_,number,within⟩ := bound.resolve_left (by intro impossible; cases impossible)
    cases number
    have quiet : ∀ t, r.kernel.task? c.tid = some t → t.signalPending = false := by
      intro t present
      apply inv.endpoint.pid1Quiet.not_pending
      simpa only [KernelData.task?,tasks,pid] using present
    obtain ⟨value,events⟩ := Cleanup.completed_reply_observation call how quiet (pid ▸ finish)
    refine ⟨?_,events.trans silent,.inr ⟨_,value,within⟩⟩
    by_cases positive : 0 < v.toInt
    · obtain ⟨kept,range,pages⟩ := back v how positive
      have original : s.external.task? c.tid = some ref.task := Option.get_mem ref.present
      have source : s.external.currentTask? = some ref.task := by
        rw [KernelData.currentTask?,ref.selected,Option.bind_some,original]
      have present : r.kernel.task? c.tid = some ref.task := by simpa only [KernelData.task?,kept.tasks] using original
      change c.args.arg2.toNat + c.args.arg3.toNat ≤ _ at range
      obtain ⟨bs,read,size⟩ := completed_read_memory how present (quiet _ present) (pid ▸ finish)
        positive (a := c.args.arg2.toNat) (by omega) (pages ref.task source)
      apply ReadOutcome.data value positive _ size (size ▸ within) (events.trans silent)
      simpa [returnedBytes,value,show 0 ≤ v.toInt by omega,guard] using read
    · exact .ended value (by omega) (events.trans silent)
  | blocked =>
    rw [how] at effect
    cases effect with
    | @blocked tid t en wait selected found phase allowed tasks =>
      have sameTid := Option.some.inj (selected.symm.trans current)
      subst tid
      have present : r.kernel.task? pid1 = some {t with phase := .blocked en wait} := by
        simp only [KernelData.task?,tasks,KernelData.setTask,Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self]
      obtain ⟨finalPhase,events⟩ := block_observed how present rfl finish
      have value := Attempt.complete_blocked how (fun t got => by
        cases Option.some.inj (got.symm.trans present); exact ⟨_,_,rfl⟩) finish
      obtain ⟨original,originalPhase,_⟩ := Attempt.ref_task ref
      have sameTask := Option.some.inj (original.symm.trans ((congrArg s.external.task? pid).trans found))
      have sameEntry := Task.Phase.syscall.inj (originalPhase.symm.trans ((congrArg Task.phase sameTask).trans phase))
      subst en
      rw [pid] at observe
      have none := observe.trans (show (Attempt.callValue u pid1).map BitVec.toInt = none by rw [value]; rfl)
      exact ⟨.waiting none (events.trans silent),events.trans silent,.inl ⟨_,_,none,args,allowed,finalPhase⟩⟩
  | _ => rw [how] at effect; cases effect

/-- The first blocking reply saves the exact scalar iterator for the
original syscall arguments and has already checked its full user range. -/
theorem read_reply_block_iterator {h s w answers u es c t entry wait}
    (inv : Invariant installed h s w) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait) :
    CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait := by
  obtain ⟨_,_,blocked | ⟨n,result,_⟩⟩ := read_site_reply_checked inv site step call pid nr
  · obtain ⟨en,saved,_,args,checked,observed⟩ := blocked
    have eq : Task.Phase.blocked entry wait = .blocked en saved := by
      simpa [found,phase] using observed
    cases eq
    rwa [← args]
  · obtain ⟨_,_,_,_,seen⟩ := Attempt.call_reply rfl call
    simp [Attempt.callValue,pid,found,phase,result] at seen

/-- The initial-reply branch of the measured read classifier. -/
theorem read_reply_classified {h s w answers u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,.reply answers,u,es⟩ c := (read_site_reply_checked inv site step call pid nr).1

/-- With initial reads classified, the only remaining observed read is a
resume of PID 1's saved call. Other decisions have no syscall observation. -/
theorem readCallClassified_of_resume
    (resume : ∀ {h s w answers u es c}, Invariant installed h s w → MachineInv s →
      siteAt h s = .readFrame → Engine.step P s (.resume pid1 answers) = .next u es →
      (Edge.mk s (.resume pid1 answers) u es).call = some c → c.tid = pid1 → c.nr = 0 →
      ReadOutcome ⟨s,.resume pid1 answers,u,es⟩ c) : ReadCallClassified := by
  intro h s w d u es c inv mi site step call pid nr
  cases d with
  | reply => exact read_reply_classified inv site step call pid nr
  | resume tid answers =>
    obtain ⟨owner,_⟩ := Attempt.call_resume rfl call
    cases owner.symm.trans pid
    exact resume inv mi site step call pid nr
  | _ => cases call

end ProvableZdr.Gate.Contracts.Wire
