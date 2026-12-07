import ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
import ProvableZdr.Gate.Proof.Sub.KfFields.SendFirstFile
import ProvableZdr.Gate.Proof.Machine.ParentPipeWrite

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts.Reply KernelFrame Extra.KernelStop Transfers

/-- Completion carries the selected parked row and its wait through rseq refresh. -/
theorem completed_park {s u : KernelState} {r : Syscalls.Result} {es}
    {shape : Wait → Prop} (blocked : r.outcome = .blocked)
    (raw : ∃ tid t e w, r.kernel.current = some tid ∧ r.kernel.task? tid = some t ∧
      t.phase = .blocked e w ∧ shape w) (done : Engine.completeSyscall P s pid1 r = .next u es) :
    ∃ t e w, u.external.task? pid1 = some t ∧ t.phase = .blocked e w ∧ shape w := by
  obtain ⟨tid,t,e,w,cur,found,phase,wait⟩ := raw
  unfold Engine.completeSyscall Rseq.guardTransition at done
  split at done
  case isFalse => contradiction
  simp only [blocked] at done
  split at done
  · rename_i ok
    have selected := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    cases Option.some.inj (cur.symm.trans selected)
    cases done
    exact ⟨_,_,_,found,phase,wait⟩
  · split at done
    · split at done
      · contradiction
      · rename_i active
        have selected : r.kernel.current = some pid1 := by simpa [bne_iff_ne] using active
        cases Option.some.inj (cur.symm.trans selected)
        cases done
        refine ⟨_,_,_,?_,show (Rseq.scheduleRefresh _).phase = _ from phase,wait⟩
        unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
        unfold KernelData.task? at found
        simp only [Std.TreeMap.get?_eq_getElem?] at found ⊢
        simp [Std.TreeMap.getElem?_modify,found]
    · contradiction

/-- An accepted blocked write through a reachable caller descriptor can only
have used the pipe or socket methods. -/
theorem blocking_target {k : KernelData} {table raw answers cpu r}
    (d : DescriptorContext k table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (tabled : k.currentFileTable? = some table) (targets : CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    (∃ p, d.openFile.target = .pipe p) ∨ ∃ sid, d.openFile.target = .socket sid := by
  rcases write_dispatch_method d fd tabled ran with ⟨_,ret⟩ | ⟨_,actual,mid,last,sp,access,_,same,method,_⟩
  · cases ret.symm.trans blocked
  have kinds : TransferTarget actual.openFile.target := same ▸
    targets _ _ _ _ tabled d.descriptorPresent d.openFilePresent
  rw [blocked] at method
  rw [←same]
  unfold FileOperations.write at method
  split at method <;> first
    | exact .inl ⟨_,by assumption⟩
    | exact .inr ⟨_,by assumption⟩
    | exact (kinds.1 _ (by assumption)).elim
    | exact (kinds.2.1 _ (by assumption)).elim
    | exact (kinds.2.2 _ (by assumption)).elim
    | (obtain ⟨_,eq⟩ := regular_write_returns _ _ _ _ method; cases eq)
    | (cases method; done)
    | skip
  all_goals
    refine BlockEntry.NeverBlocks.elim ?_ method
    first | unfold DriverFile.transferGap | skip
    repeat' nonblocking_step

/-- The socket selected by a newly blocked write still occupies PID 1's own
slot after completion. Both its held reference and its write classification
are those of the original pending call. -/
theorem write_reply {h s w u es answers r}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1OutstandingWrite u ∧ OwnsWait u.external := by
  obtain ⟨cur,was,ph⟩ := pendingSyscall_lookup call
  let n := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
  obtain ⟨ofd,tar,view,good⟩ := mi.fds.writePending (number := n) ⟨call.task,was,ph,nr,rfl⟩
  have resolved := view.pending _ was ph
  simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at resolved
  obtain ⟨table,tabled,desc,slot,rfl⟩ := resolved
  obtain ⟨file,opened,rfl⟩ := view.opened
  let d : DescriptorContext s.external table := ⟨n,desc,file,slot,opened⟩
  have current : s.external.currentFileTable? = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,was,Option.bind_some] using tabled
  have dispatch := ran
  rw [nr] at dispatch
  have tgt := ChildCases.callerTargets mi call
  rcases blocking_target d rfl current tgt dispatch blocked with ⟨p,pipe⟩ | ⟨sid,sock⟩
  · refine ⟨(parent_blocked_pipe_write inv mi call d nr rfl current pipe ran blocked done_ step).1,?_⟩
    obtain ⟨t,e,w,row,phase,held⟩ := blocked_pipe_reply d rfl current pipe dispatch blocked done_
    rintro t' e' it hit (recv | send) <;> cases Option.some.inj (row.symm.trans hit) <;>
      cases held <;> first | cases phase.symm.trans recv | cases phase.symm.trans send
  obtain ⟨t,e,wait,row,phase,it,rfl,id⟩ := completed_park blocked
    (socket_write_park d rfl current sock mi.sockets dispatch blocked) done_
  have sameEntry : e = call.entry := by
    obtain ⟨old,prev,kept | ⟨_,parked⟩⟩ := (Pid1Phase.reply inv mi step).task t row
    · cases Option.some.inj (was.symm.trans prev)
      rcases (show Coverage.Carries t.phase e from .inr (.inl ⟨_,phase⟩)).of_kept kept with
        eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [ph] at eq <;> cases eq <;> rfl
    · cases phase.symm.trans parked
  subst e
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨handler,normal⟩ := Handlers.closed ready mi.sockets tgt (ChildCases.ioctlSite mi call)
    (show (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers by rw [nr]; decide) ran
  have back := (Pid1SlotsBack.of_replied handler.replied).trans
    (.of_kept (ChildKept.complete (handler.ready ready) normal.1 done_))
  have quiet := ScheduleRows.complete (handler.ready ready) normal.1 done_
  obtain ⟨old,beforeEq,tableEq⟩ := back.task _ row
  cases Option.some.inj (was.symm.trans beforeEq)
  have «slots» := (KernelFrame.descriptor_transfer mi call (by rw [nr]; decide) ran).entries
  obtain ⟨afterTable,afterAt,afterSlot,alive⟩ := «slots» call.task.fileTable n desc
    ⟨table,tabled,slot,Option.isSome_of_eq_some opened⟩
  have own : OwnSlot u.external t it.file := ⟨afterTable,n,desc,by
    simpa only [KernelData.fileTable?,quiet.tables,tableEq] using afterAt,afterSlot,id.symm⟩
  have live : (u.external.openFiles.openFiles.get? desc.openFileId).isSome = true := by
    simpa only [quiet.opened] using alive
  obtain ⟨afterFile,found,kind⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
    ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors.transportOpen) back.files view.opened good live
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro entry number ⟨b,hit,pending,_⟩
    cases Option.some.inj (row.symm.trans hit)
    cases phase.symm.trans pending
  · rintro entry ⟨b,w',_,hit,saved,_⟩
    cases Option.some.inj (row.symm.trans hit)
    cases (Task.Phase.blocked.inj (phase.symm.trans saved)).1
    exact ⟨desc.openFileId,afterFile.target,WriteFdView.of_blocked row phase
      (show (Wait.socket (.vsock (.send it))).references.head? = some desc.openFileId from congrArg some id)
      ⟨afterFile,found,rfl⟩ _,kind⟩
  · rintro b entry iter hit (recv | send) <;> cases Option.some.inj (row.symm.trans hit)
    · cases phase.symm.trans recv
    · cases phase.symm.trans send
      exact own

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
