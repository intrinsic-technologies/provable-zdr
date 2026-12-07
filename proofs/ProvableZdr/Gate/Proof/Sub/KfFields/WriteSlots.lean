import ProvableZdr.Gate.Proof.Sub.KfFields.ParentPassiveReply

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs ForkHistory KernelFrame Extra.KernelStop Contracts.Reply

/-- A blocked scalar write retains the description selected by the descriptor
number in its saved entry, including when the writer is blocked on a pipe. -/
def WriteSlots (s : KernelState) : Prop :=
  ∀ {t e w}, s.external.task? pid1 = some t → t.phase = .blocked e w →
    Engine.syscallNumber e.context = 1 → ∃ fd, w.references.head? = some fd ∧
      descriptorId s pid1 ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some fd

theorem WriteSlots.forth {s u : KernelState} (old : WriteSlots s)
    («slots» : SlotIdsKept s u) (waits : ParentRaw.WaitBack s.external u.external) : WriteSlots u := by
  intro t e w found phase nr
  obtain ⟨reason,⟨b,was,prior⟩,change⟩ := waits.waits ⟨t,found,phase⟩
  obtain ⟨fd,head,slot⟩ := old was prior nr
  exact ⟨fd,(show reason.references.head? = w.references.head? by cases change <;> rfl) ▸ head,
    «slots» _ _ slot⟩

theorem WriteSlots.resume {s u tid answers es} (mi : MachineInv s) (old : WriteSlots s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : WriteSlots u := by
  intro t e w found phase nr
  have frame := KernelFrame.resume mi step
  obtain ⟨_,_,a,saved,prev,_,_,pre,ph,history,_,_⟩ := frame.trace
  have origin : ∃ b reason, s.external.task? pid1 = some b ∧ b.phase = .blocked e reason ∧
      reason.references.head? = w.references.head? ∧ t.fileTable = b.fileTable := by
    by_cases active : tid = pid1
    · subst tid
      obtain rfl := (history.self t found).2.2.1 e (.inl ⟨w,phase⟩)
      exact ⟨a,prev,pre,ph,(pid1_retry_references mi pre ph step found phase).1,(history.self t found).2.1⟩
    · obtain ⟨reason,⟨b,was,prior⟩,change⟩ := frame.passive.waits _ _ _ (Ne.symm active) ⟨t,found,phase⟩
      obtain ⟨b',hit,kept⟩ := history.others _ _ (Ne.symm active) found
      cases Option.some.inj (was.symm.trans hit)
      exact ⟨_,reason,was,prior,by cases change <;> rfl,kept.2.1⟩
  obtain ⟨b,reason,was,prior,head,same⟩ := origin
  obtain ⟨fd,ref,slot⟩ := old was prior nr
  exact ⟨fd,head ▸ ref,by simpa only [descriptorId,was,found,Option.bind_eq_bind,Option.bind_some,
    KernelData.fileTable?,frame.passive.tables,same] using slot⟩

theorem WriteSlots.blocked {h s w u es answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : WriteSlots u := by
  intro t e w found ph number
  obtain rfl := wait_entry inv mi call found ph step
  obtain ⟨cur,was,callPh⟩ := pendingSyscall_lookup call
  let n := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
  obtain ⟨fd,target,v,good⟩ := mi.fds.writePending (number := n) ⟨call.task,was,callPh,nr,rfl⟩
  have resolved := v.pending _ was callPh
  simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at resolved
  obtain ⟨table,tableAt,desc,slot,rfl⟩ := resolved
  obtain ⟨file,live,kind⟩ := v.opened
  let d : Syscalls.Files.DescriptorContext s.external table := ⟨n,desc,file,slot,live⟩
  have current : s.external.currentFileTable? = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,was,Option.bind_some] using tableAt
  have target := ChildCases.callerTargets mi call
  have dispatch := nr ▸ ran
  have head : w.references.head? = some desc.openFileId := by
    rcases blocking_target d rfl current target dispatch blocked with ⟨p,pipe⟩ | ⟨sid,sock⟩
    · obtain ⟨b,e',w',hit,h,ref⟩ := blocked_pipe_reply d rfl current pipe dispatch blocked done_
      cases Option.some.inj (hit.symm.trans found)
      cases (Task.Phase.blocked.inj (h.symm.trans ph)).2
      exact ref.held
    · obtain ⟨b,e',_,hit,h,it,rfl,id⟩ := completed_park blocked
        (socket_write_park d rfl current sock mi.sockets dispatch blocked) done_
      cases Option.some.inj (hit.symm.trans found)
      cases (Task.Phase.blocked.inj (h.symm.trans ph)).2
      exact congrArg some id
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [nr]; decide
  obtain ⟨handler,normal⟩ := Handlers.closed ready mi.sockets target (ChildCases.ioctlSite mi call) listed ran
  have complete := ChildKept.complete (handler.ready ready) normal.1 done_
  obtain ⟨b,hit,same⟩ := ((Pid1SlotsBack.of_replied handler.replied).trans (.of_kept complete)).task t found
  cases Option.some.inj (was.symm.trans hit)
  obtain ⟨tab,tr,slot',_⟩ := (KernelFrame.descriptor_transfer mi call (by rw [nr]; decide) ran).entries _ _ _
    ⟨table,tableAt,slot,Option.isSome_of_eq_some live⟩
  have finalTab : u.external.fileTable? t.fileTable = some tab := by
    simpa only [KernelData.fileTable?,(ScheduleRows.complete (handler.ready ready) normal.1 done_).tables,same] using tr
  exact ⟨desc.openFileId,head,by
    change descriptorId u pid1 n = some desc.openFileId
    simp only [descriptorId,found,Option.bind_eq_bind,Option.bind_some,finalTab,slot',Option.pure_def]⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
