import ProvableZdr.Gate.Proof.Machine.Pid1Slots
import ProvableZdr.Gate.Proof.Machine.ResumeDescriptors
import ProvableZdr.Gate.Proof.Machine.ReplyDescriptors
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorRetryRows
import ProvableZdr.Gate.Contracts.Descriptors.BlockedWrite

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Contracts.Reply

private theorem writeClass {n a b} (same : TargetKept a b) (old : Pid1WriteTargetAt n a) :
    Pid1WriteTargetAt n b := by
  rcases same with rfl | ⟨x,y,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩
  · exact old
  all_goals
    refine ⟨fun eq => ?_, fun eq => ?_, fun bounds => ?_, fun _ _ => nofun⟩
    · obtain ⟨_,bad⟩ := old.1 eq; cases bad
    · rcases old.2.1 eq with bad | ⟨_,bad⟩ <;> cases bad
    · obtain ⟨_,bad⟩ := old.2.2.1 bounds; cases bad

private theorem entryRows {s u tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : EntriesKept s.external u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, last, body, eq⟩ := Resume.run_value ran
  obtain ⟨_,_,_,_,rows⟩ := Fields.PeerPages.Retry.growing_descriptors
    mi.peerPages ready mi.pid1.noKvm mi.sockets (facts.waits tid) body
  change EntriesKept s.external r.kernel
  rw [eq]; exact rows.entries

private theorem waitHead {w old : Wait} (changed : WaitChange old w) : old.references.head? = w.references.head? := by
  cases changed <;> rfl

private theorem transportOpen {s u : KernelState} {fd n target} (kept : FilesKept s.external u.external)
    (old : ∃ f, s.external.openFiles.openFiles.get? fd = some f ∧ f.target = target)
    (good : Pid1WriteTargetAt n target) (live : (u.external.openFiles.openFiles.get? fd).isSome = true) :
    ∃ f, u.external.openFiles.openFiles.get? fd = some f ∧ Pid1WriteTargetAt n f.target := by
  obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨b,was,_,kind⟩ := kept.opened _ f hit
  obtain ⟨a,prev,rfl⟩ := old
  cases Option.some.inj (prev.symm.trans was)
  exact ⟨f,hit,writeClass kind good⟩

/-- A retry has no newly issued ioctl or fork entry. Passive waits and descriptor
slots come from the frame. For the retried parent, only the saved operation and its
held reference matter, including when it blocks again with a new transfer offset. -/
theorem resume_of_rows {s u es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (fork : ForkPipeStatuses u)
    (recorded : tid = pid1 → ∀ t e, u.external.task? pid1 = some t → t.phase ≠ .syscall e)
    (ownWrite : tid = pid1 → ∀ t e w fd, u.external.task? pid1 = some t → t.phase = .blocked e w →
      Engine.syscallNumber e.context = 1 → w.references.head? = some fd →
      ∃ old, Coverage.WaitingAt s.external pid1 e old ∧ old.references.head? = some fd)
    (waitLive : ∀ t e w fd, u.external.task? pid1 = some t → t.phase = .blocked e w →
      Engine.syscallNumber e.context = 1 → w.references.head? = some fd →
      (u.external.openFiles.openFiles.get? fd).isSome = true)
    (ownSocket : tid = pid1 → ∀ t e it, u.external.task? pid1 = some t →
      (t.phase = .blocked e (.socket (.vsock (.receive it))) ∨ t.phase = .blocked e (.socket (.vsock (.send it)))) →
      Pid1DescriptorRetains s it.file) : Pid1CallFds u := by
  have frame := KernelFrame.resume mi step
  obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := frame.trace
  have «slots» := entryRows mi step
  refine ⟨⟨?_,?_⟩, fun n => ⟨Pid1NsmIoctlCore.resume mi step, ?_⟩, fork⟩
  · rintro e n ⟨t,hit,phase,nr,arg⟩
    by_cases act : pid1 = tid
    · exact (recorded act.symm t e hit phase).elim
    obtain ⟨b,was,keeps⟩ := history.others pid1 t act hit
    have ph := keeps.2.2.1 e phase
    obtain ⟨fd,target,view,good⟩ := mi.fds.writePending ⟨b,was,ph,nr,arg⟩
    have held := view.pending b was ph
    simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at held
    obtain ⟨tab,table,d,slot,id⟩ := held
    obtain rfl := id
    obtain ⟨f,opened,_⟩ := view.opened
    obtain ⟨tab',tabAt,fdAt,live⟩ := «slots» b.fileTable n d ⟨tab,table,slot,Option.isSome_of_eq_some opened⟩
    obtain ⟨f',found,kind⟩ := transportOpen frame.files view.opened good live
    refine ⟨d.openFileId,f'.target,⟨⟨f',found,rfl⟩,fun _ _ _ => ?_,?_⟩,kind⟩
    · simp only [descriptorId,hit,Option.bind_eq_bind,Option.bind_some,keeps.2.1,tabAt,fdAt,Option.pure_def]
    · intro oth wait row blocked
      cases Option.some.inj (row.symm.trans hit)
      cases phase.symm.trans blocked
  · rintro e ⟨t,wait,fd,hit,phase,nr,head⟩
    have origin : ∃ prev, Coverage.WaitingAt s.external pid1 e prev ∧ prev.references.head? = some fd := by
      by_cases active : pid1 = tid
      · exact ownWrite active.symm _ _ _ _ hit phase nr head
      obtain ⟨prev,before,change⟩ := frame.passive.waits _ _ _ active ⟨t,hit,phase⟩
      exact ⟨prev,before,(waitHead change).trans head⟩
    obtain ⟨prev,⟨b,was,ph⟩,ref⟩ := origin
    obtain ⟨id,tar,view,good⟩ := mi.fds.writeBlocked ⟨b,prev,fd,was,ph,nr,ref⟩
    cases Option.some.inj (ref.symm.trans (view.blocked b prev was ph))
    obtain ⟨f,opened,kind⟩ := transportOpen frame.files view.opened good (waitLive t e wait fd hit phase nr head)
    exact ⟨fd,f.target,WriteFdView.of_blocked hit phase head ⟨f,opened,rfl⟩ _,kind⟩
  · intro t e it hit ph
    have before : Pid1DescriptorRetains s it.file := by
      by_cases active : pid1 = tid
      · exact ownSocket active.symm _ _ _ hit ph
      rcases ph with read | write
      · obtain ⟨_,⟨b,was,prior⟩,change⟩ := frame.passive.waits _ _ _ active ⟨t,hit,read⟩
        cases change
        exact mi.fds.blockedSession was (.inl prior)
      · obtain ⟨_,⟨b,was,prior⟩,change⟩ := frame.passive.waits _ _ _ active ⟨t,hit,write⟩
        cases change
        exact mi.fds.blockedSession was (.inr prior)
    simpa only [Pid1DescriptorRetains,KernelData.fileTable?,frame.passive.tables] using before

/-- The CPU is lent to PID 1 during its retry. The finished decision restores a selection away from it. -/
theorem parent_fork_statuses {s u answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : ForkPipeStatuses u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hist,_,around⟩ := (KernelFrame.resume mi step).trace
  intro selected
  exact (around.away (hist.current _ selected.1)).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
