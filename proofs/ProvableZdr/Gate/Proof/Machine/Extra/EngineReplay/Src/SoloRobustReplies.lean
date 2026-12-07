import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustIO

/-! The reply obligation `SoloRobustReplies`, discharged. Each allowed raw handler keeps
`SoloRobust` (`SoloRobustRaw`, `SoloRobustIO`, `SoloRobustExit`). Its completion then installs the
return, scans pending signals and refreshes rseq. This follows `SoloReturn` and
`soloCompleteTransfer`. A default-fatal signal stages the group through `fatalWithCleanup`,
and its inline path publishes an exit, which the live prefix excludes. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

local macro "lx_finishSignalDelivery%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))
local macro "lx_killProcessStep%" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

/-- The return to user space keeps every robust head. -/
theorem soloRefreshR {tid s u es out} (old : SoloRobust s.external)
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : SoloRobust u.external ∧ out = es := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error err => rw [ran] at step; cases err <;> contradiction
  | ok k =>
    rw [ran] at step
    cases step
    refine ⟨?_,rfl⟩
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · let R := fun k u => SoloRobust k → SoloRobust u
      exact Files.refresh_relation R (fun _ => id) (fun a b => b ∘ a)
        (fun copied base => base.memory (Procs.MemoryFrame.copy copied))
        (fun k t base => base.modifySame t Rseq.clear (fun _ => rfl) (fun _ => rfl))
        (fun k t base => base.modifySame t _ (fun _ => rfl) (fun _ => rfl)) ran old
    · cases ran; exact old

private theorem dequeueR {tid k t} (h : SoloRobust k) (row : k.task? tid = some t) (info : Signal.Info) :
    SoloRobust (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · refine SoloRobust.modifySame ?_ _ _ (fun _ => rfl) (fun _ => rfl)
    exact h.setSame row _ rfl rfl
  · refine SoloRobust.modifySame ?_ _ _ (fun _ => rfl) (fun _ => rfl)
    exact h.of_tables

/-- `soloKill`, for the robust head: the staged group keeps it and the inline path is not live. -/
private theorem soloKillR {tid s u es out status} (h : SoloReturning tid s.external) (rob : SoloRobust s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (lx_killProcessStep%) s tid.toProcessId status es false = .next u out) :
    SoloRobust u.external := by
  obtain ⟨t,row,user,files⟩ := h.active
  obtain ⟨proc,group,_⟩ := h.facts.1.group t row
  have pid := (h.facts.1.owner _ _ row).2
  have belongs : (tid,t) ∈ s.external.threadsInOrder tid.toProcessId := by
    simp [KernelData.threadsInOrder,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,pid]
  have edge : (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
      | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
      | .error err => .ofStop .unsupportedForm err) = .next u out := step
  by_cases work : t.robustHead ≠ 0 ∨ t.clearChildTid ≠ 0
  · have raw := fatalWithCleanup status group belongs work ordinary
    rw [raw] at edge
    cases edge
    apply rob.staged h.facts.2.1
    intro p listed
    simp only [KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at listed
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed.1
  · have zero : t.robustHead = 0 := Classical.byContradiction (fun bad => work (.inl bad))
    have clear : t.clearChildTid = 0 := Classical.byContradiction (fun bad => work (.inr bad))
    cases raw : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
    | error err => rw [raw] at edge; cases err <;> contradiction
    | ok r =>
      have events := inlineFatalReports status row (h.facts.1.singleton row) (.inl user)
        (pid ▸ group) (pid ▸ ordinary) zero clear files (pid ▸ raw)
      simp only [raw,events] at edge
      cases edge
      simp only [Ladder.exitStatus?,List.findSome?_append,List.findSome?_cons] at live
      cases h : es.findSome? (fun | .exit _ st => some st | _ => none) <;> simp at live

private theorem soloScanR {tid s u es out} (fuel : Nat) (old : SoloReturning tid s.external) (rob : SoloRobust s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : SoloRobust u.external := by
  have finish {s : KernelState} (h : SoloRobust s.external)
      (r : (lx_finishSignalDelivery%)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : SoloRobust u.external := by
    split at r <;> rw [KernelFrame.finish_external r]
    · exact h.modifySame _ _ (fun _ => rfl) (fun _ => rfl)
    · exact h
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish rob ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish rob ran
    rename_i task row
    split at ran <;> try exact finish rob ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc found
    let k := Files.dequeueSignal s.external tid task info
    have after := Src.Copies.SoloReturning.dequeue old row info
    have robAfter : SoloRobust k := dequeueR rob row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      ih after robAfter next
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have disposition : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases old.facts.2.2 _ _ found _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [disposition,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        rename_i core
        have pid := (old.facts.1.owner _ _ row).2
        apply soloKillR (s := {s with external := k}) (es := es) (status := .killed info.number core) after robAfter ordinary live
        rw [← pid]
        exact ran

private theorem soloDeliverR {tid s u es out} (old : SoloReturning tid s.external) (rob : SoloRobust s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SoloRobust u.external := by
  have keep (res : Step.Result) (run : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → SoloRobust v.external) :
      SoloRobust u.external := by
    cases res with
    | next v events =>
      have same : out = events := by
        cases refresh : Rseq.refreshIfNotified v.external tid with
        | error err => cases err <;> simp [Rseq.onUserReturn,refresh,Step.Result.ofStop] at run
        | ok k => simp only [Rseq.onUserReturn,refresh,Step.Result.next.injEq] at run; exact run.2.symm
      exact (soloRefreshR (pre v events rfl (same ▸ live)) run).1
    | _ => cases run
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact soloScanR _ old rob ordinary allowed result
  · rw [KernelFrame.finish_external result]; exact rob

/-- `soloCompleteReturn`, for the robust head. -/
theorem soloCompleteReturnR {s u tid} {r : Syscalls.Result} {value es} (ordinary : tid.toProcessId ≠ .namespaceInit)
    (raw : SoloFacts tid r.kernel) (rob : SoloRobust r.kernel)
    (files : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloRobust u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have row := TaskAt.lookup c.toTaskAt
    apply soloDeliverR (s := resumed) (es := r.events) _ _ ordinary live step
    · have updated := raw.set row {c.task with phase := .user} rfl trivial
      refine ⟨updated,{c.task with phase := .user},?_,rfl,files c⟩
      change (r.kernel.setTask tid _).task? tid = _
      rw [task?_setTask,ite_eq_left rfl]
    · exact rob.setLive row _ (rob.rows _ _ row).1 (fun _ => nofun)

/-- `soloCompleteTransfer`, for the robust head. -/
theorem soloCompleteTransferR {s u tid es} {r : Syscalls.Result} (raw : SoloTransfer tid r.kernel)
    (rob : SoloRobust r.kernel)
    (shape : Walk.NoRestore r.outcome) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (clean : NoHiddenCompletions u) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloRobust u.external := by
  rcases raw with held | ⟨t,e,w,sel,row,phase⟩
  · cases out : r.outcome with
    | returns v =>
      exact soloCompleteReturnR ordinary held.1 rob
        (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live step
    | exits => rw [(completeSyscall_exits out step).1]; exact rob
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | blocked =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
      split at step <;> try contradiction
      split at step
      · cases step; exact rob.of_tables
      · split at step <;> try contradiction
        rename_i task hit
        have ok := held.1.2.1 tid _ hit
        contradiction
  · have pending : r.kernel.pendingSyscall? tid = none := by
      cases found : r.kernel.pendingSyscall? tid with
      | none => rfl
      | some c =>
        obtain ⟨_,atTask,call⟩ := pendingSyscall_lookup c
        cases Option.some.inj (row.symm.trans atTask)
        rw [phase] at call; contradiction
    cases out : r.outcome with
    | restores ctx fp => exact (shape.1 _ _ out).elim
    | executes entry stack => exact (shape.2 _ _ out).elim
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,phase,Task.exitWork,sel] at step
      split at step <;> contradiction
    | returns v =>
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,pending] at step
      -- lean-x86: a returned restart code is one of two gaps.
      have gaps : ∀ (c : Prop) [Decidable c] (a b) (x : KernelState) (y : List Event),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next x y := by
        intro c _ a b x y
        split <;> nofun
      repeat' (split at step <;> try contradiction)
      all_goals exact (gaps _ _ _ _ _ step).elim
    | blocked =>
      obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp
        (Src.Copies.blockedObserved out row phase step)
      exact ((clean tid after found).2.1 _ _ wait).elim

/-- `soloPendingAllowed`, for the robust head. -/
theorem soloPendingAllowedR {loaded tid ports past s u es nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloFacts tid s.external) (rob : SoloRobust s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    (live : Ladder.exitStatus? es = none) : SoloRobust u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRawR tid s.external := ⟨⟨h,files.nonSocket⟩,rob⟩
  rcases Src.Copies.soloNumbers ok with read | write | rfl | number
  · obtain ⟨after,shape⟩ := SoloIO.readReply base.1 files call.selected read ran
    exact soloCompleteTransferR after (SoloIOR.readReplyR rob files call.selected read ran) shape ordinary
      (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist before base.1 ordinary call.selected write ran
    exact soloCompleteTransferR after (SoloIOR.writeReplyR safe hist before base ordinary call.selected write ran)
      shape ordinary (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,exits⟩ := soloExitGroupR base ordinary ran
    rw [(completeSyscall_exits exits done_).1]
    exact after.2
  · have rawFacts : SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
      rcases number with rfl | rfl | rfl | ⟨rfl,option⟩ | basic
      · exact soloOpenR base ran
      · exact soloCloseR base ran
      · exact soloIoctlR base files call.selected ran
      · exact soloArchR base call option ran
      · exact soloBasicReplyR base basic ran
    obtain ⟨after,v,returns⟩ := rawFacts
    exact soloCompleteReturnR ordinary after.1.1 after.2
      (fun c => SoloNonSocket.terminal after.1.2 (TaskAt.lookup c.toTaskAt)) returns live done_

/-- The reply obligation of `soloRobustAtPrefix` holds. -/
theorem soloRobustReplies : SoloRobustReplies := by
  intro loaded tid ports pre s ans u es call r safe ordinary hist prior facts rob ok _ ran done_ step live
  exact soloPendingAllowedR safe hist prior facts rob ordinary call ok ran done_ step live

/-- `SoloRobust` along an admitted standalone prefix that has not published its exit. -/
theorem soloRobustAtPrefixOf {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloRobust s.external :=
  soloRobustAtPrefix soloRobustReplies launch safe history prior

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
