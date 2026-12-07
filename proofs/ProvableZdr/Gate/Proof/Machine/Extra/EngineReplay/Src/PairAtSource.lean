import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.RecordedSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairGroupControl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairRawControl
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Dispatch H8 at the actual launch and the reached syscall site. -/
def ReachedReplyDispatch : Prop :=
  ∀ {b req weights run loaded}, runqLaunch gateElf b req weights run loaded →
    ∀ n ∈ Llama2c.allowedNumbers, n ≠ Llama2c.SYS_exit_group → ReplyHandlerSrc run loaded n

/-- After a reply, the selected engine can no longer be awaiting a syscall answer. -/
theorem noPendingAfterReply {h j w answers finish events tid} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (step : Engine.step P j (.reply answers) = .next finish events) :
    KernelData.PendingSyscall finish.external tid → False := by
  intro ref
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup ref
  have mi := src.machine
  obtain ⟨_,procs⟩ := mi.procs
  exact Contracts.Wire.reply_clears_selected_pending mi.seccomp procs.noNotification
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    (fun call pending ran => ChildCases.childReplyHandler inv mi (SourceFacts.child inv src) call pending ran)
    (fun cur found ph ran => ChildCases.childReplyExit inv mi cur found ph ran)
    (fun cur found ph ran => ChildCases.childReplyExec inv mi cur found ph ran) step
    ⟨cur,ref.task,row,phase⟩

private theorem modePhases {run : ChildRun} {finish next t}
    (mode : runSem run (engineSocketView finish) next) (row : finish.external.task? run.tid = some t) :
    t.phase = .user ∨ (∃ entry, t.phase = .syscall entry) ∨ (∃ ctx, t.phase = .parked ctx) ∨
      ∃ work, t.phase = .exiting work := by
  cases mode with
  | user act _ => exact .inl (by simpa [task_view,row] using act.active)
  | syscall e joint _ _ _ => exact .inr (.inl ⟨e,by simpa [task_view,row] using joint⟩)
  | parked child _ _ _ away view _ _ _ _ _ _ _ _ _ =>
    exact .inr (.inr (.inl ⟨_,by simpa [row] using ChildMode.parked_task child away view⟩))
  | exited dying => exact .inr (.inr (.inr (dying t row)))

/-- A non-exit call of this live, measured engine leaves the thread group live. -/
theorem replyGroupLive {h j w i q run joint b req weights loaded past s jt st entry answers finish events}
    (safe : Llama2c.PrefixConfined engineElf) (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (site : ChildSyscallSiteSrc run loaded j s jt st entry)
    (ordinary : (Engine.syscallNumber entry.context).toNat ≠ Llama2c.SYS_exit_group)
    (alive : Unkilled j run.tid) (step : Engine.step P j (.reply answers) = .next finish events) :
    Ladder.exitStatus? events = none ∧ Unkilled finish run.tid ∧
      ∀ t, finish.external.task? run.tid = some t → t.exitWork = none := by
  exact PairControl.ordinary inv src site.joint site.call.allowed ordinary alive step
    (fun _ => PairControl.ordinaryFrame safe inv src rec cur launch pre source site ordinary)

/-- Stdin bytes at a pair of reply successors. The projected input layout supplies this
observation by concatenating its equal buffer payloads. -/
def ReplyInputBytes : Prop :=
  ∀ {h j w i q run joint b req weights loaded past s jt st e answers finish next events},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → ChildSyscallSiteSrc run loaded j s jt st e →
    (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_exit_group → Unkilled j run.tid →
    Engine.step P j (.reply answers) = .next finish events → Engine.step P s (.reply answers) = .next next events →
    ∀ t, finish.external.task? run.tid = some t → (t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) →
      Llama2c.pipeBytes finish run.source = Llama2c.pipeBytes next soloPorts.source

theorem bytesOfInputLayout {run : ChildRun} {j s : KernelState}
    (layout : ∃ p q, j.external.pipe? run.source = some p ∧ s.external.pipe? soloPorts.source = some q ∧
      p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes) :
    Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source := by
  obtain ⟨p,q,jp,sq,same⟩ := layout
  simpa only [Llama2c.pipeBytes,jp,sq,Option.map_some,Option.getD_some,List.flatMap_def] using
    congrArg List.flatten same

/-- The recorded-site form of the pairing. Its caller has already located the current attempt. -/
theorem engineReplyPairAtSource (safe : Llama2c.PrefixConfined engineElf) (h0 : RecordedSiteSrc)
    (handlers : ReachedReplyDispatch) (stdin : ReplyInputBytes)
    {h j w i q answers finish events run joint b req weights loaded past s t saved}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .syscall saved)
    (ordinary : (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group)
    (alive : Unkilled j run.tid) (step : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, ReplyOutcome run j s finish next answers events := by
  obtain ⟨st,site⟩ := h0 ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ current found phase
  have prior := source.live t found (by simp [Task.exitWork,phase])
  obtain ⟨next,solo,same,mode⟩ := handlers launch _ site.call.allowed ordinary site rfl pre.history.admitted prior step
  obtain ⟨quiet,group,live⟩ := replyGroupLive safe inv src rec cur launch pre source site ordinary alive step
  refine ⟨next,solo,same,quiet,group,live,fun _ _ _ => mode,
    fun ref => (noPendingAfterReply inv src step ref).elim,?_,?_,
    stdin inv src rec cur launch pre source site ordinary alive step solo⟩
  · intro task entry row wait
    rcases modePhases mode row with p | ⟨_,p⟩ | ⟨_,p⟩ | ⟨_,p⟩ <;>
      rcases wait with ⟨_,blocked⟩ | ⟨_,interrupted⟩ <;> simp_all
  · intro task cause row trap
    rcases modePhases mode row with p | ⟨_,p⟩ | ⟨_,p⟩ | ⟨_,p⟩ <;> simp_all

/-- The descriptor relation at the two successors supplies the input bytes. -/
theorem replyInputBytesOfFiles (files : ReplyFilesSrc) : ReplyInputBytes := by
  intro h j w i q run joint b req weights loaded past s jt st e answers finish next events
    inv src rec cur launch pre source site ordinary alive step solo t row phase
  have live : t.exitWork = none := by
    rcases phase with user | ⟨_,parked⟩
    · simp [Task.exitWork,user]
    · simp [Task.exitWork,parked]
  obtain ⟨p,q,jp,sq,same,_⟩ := (files inv src rec cur launch pre source site.joint.current site.joint.found
    site.joint.phase ordinary alive step solo t row live).stdin
  exact bytesOfInputLayout ⟨p,q,jp,sq,same⟩

theorem engineReplyPairOfReached (safe : Llama2c.PrefixConfined engineElf) (h0 : RecordedSiteSrc)
    (handlers : ReachedReplyDispatch) (stdin : ReplyInputBytes) : EngineReplyPairSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved
  exact engineReplyPairAtSource safe h0 handlers stdin

/-- The paired reply from the recorded site, the handlers and the descriptor relation. -/
theorem engineReplyPairOfFiles (safe : Llama2c.PrefixConfined engineElf) (h0 : RecordedSiteSrc)
    (handlers : ReachedReplyDispatch) (files : ReplyFilesSrc) : EngineReplyPairSrc :=
  engineReplyPairOfReached safe h0 handlers (replyInputBytesOfFiles files)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
