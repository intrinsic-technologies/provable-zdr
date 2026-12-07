import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIO

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

/-- A ready kernel running a default-fatal signal either rejects the death
of global init or starts the exit work of a different group alongside init. -/
private theorem fatal (pid : ProcessId) (st : ExitStatus) : Acts (Exit.fatal pid st) := by
  have classify (c : Context) (h : ParentState base c.kernel) :
      (∃ err, (Exit.fatal pid st).run c = .error err ∧ ∀ i a n r, err ≠ .input (.grewStack i a n r)) ∨
      ∃ proc, c.kernel.process? pid = some proc ∧ pid ≠ .namespaceInit ∧
          (Exit.fatal pid st).run c = .ok (.exits,
            {c with kernel := VM.startGroupExitMembers c.kernel pid proc st (c.kernel.threadsInOrder pid)}) := by
    by_cases same : pid = .namespaceInit
    · subst pid
      left
      unfold Exit.fatal
      simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,h.ready.root]
      exact ⟨_,rfl,fun _ _ _ _ => nofun⟩
    have permitted : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit,same]
    cases row : c.kernel.process? pid with
    | none =>
      left
      unfold Exit.fatal
      simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,permitted,liftRequire,
        StateT.run_pure,Files.commit_group_eq,row]
      exact ⟨_,rfl,fun _ _ _ _ => nofun⟩
    | some proc =>
      obtain ⟨init,hit,group⟩ := Option.map_eq_some_iff.mp h.ready.init
      exact .inr ⟨proc,rfl,same,fatal_run_with_peer _ row (Procs.fatal_has_peer hit group same) permitted⟩
  constructor
  · intro c d out h ran
    have ready := (Handled.fatal h.ready ran).1.ready h.ready
    obtain ⟨init,hit,group⟩ := Option.map_eq_some_iff.mp h.ready.init
    rcases classify c h with ⟨_,bad,_⟩ | ⟨proc,_,other,ok⟩
    · rw [bad] at ran; contradiction
    have free := (InitSame.fatal_child ⟨init,hit,group⟩ other ran).noKvm h.free
    have fs := Files.fatal_with_init h.ready.root ⟨init,hit,group⟩ ran
    have sock : OnlyVsockSockets d.kernel := fun id sk row => h.sockets id sk (by
      simpa only [KernelData.socket?,fs.sockets] using row)
    rw [ok] at ran; cases ran
    have orig : TaskSpaceOrigins c.kernel c.kernel := fun i t row => ⟨t,row,rfl⟩
    have origins := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
      orig pid proc st (c.kernel.threadsInOrder pid)
    have stored := Stored.groupExit c.kernel pid proc st (c.kernel.threadsInOrder pid)
    refine ⟨h.memory.trans (.of_tables origins stored.spaces fs.filesystem stored.backing) h.allocated,
      h.allocated,?_,ready,free,sock⟩
    intro t current; cases current
  · intro c i a n r h ran
    rcases classify c h with ⟨err,bad,never⟩ | ⟨_,_,_,ok⟩
    · rw [bad] at ran; exact (never _ _ _ _ (Except.error.inj ran)).elim
    · rw [ok] at ran; contradiction

private theorem prepare (target : Tid) (t : Task) (sig : Nat)
    (io : sig = Signal.SIGPIPE ∨ sig = Signal.SIGXFSZ) : Acts (SendSignal.prepare target t sig Signal.SI_USER) := by
  have discard_ (p : ProcessId) : Acts (SendSignal.discardInitStop p sig) := by
    rcases io with rfl | rfl <;> exact ParentAction.ret false
  have act (g : Process) : Acts (SendSignal.action g sig) := by unfold SendSignal.action; repeat' parent_packet
  have ignored (k p b a) : Acts (SendSignal.ignored k p b a sig) := by unfold SendSignal.ignored; repeat' parent_packet
  have info (t p proc user) : Acts (SendSignal.queueEntry t p proc user sig Signal.SI_USER) := by
    unfold SendSignal.queueEntry
    repeat' first | (unfold SendSignal.QueueAllocation.read) | parent_packet
  unfold SendSignal.prepare
  repeat' first | with_reducible apply discard_ | with_reducible apply act | with_reducible apply ignored
                | with_reducible apply info | with_reducible apply ParentAction.task
                | with_reducible apply ParentAction.process | parent_packet

private theorem enqueue (tid : Tid) (info : Signal.Info) : Acts (SendSignal.queue tid info) := by
  apply ParentAction.changed
  intro k h
  let f (t : Task) := {t with pendingSignals := t.pendingSignals ++ [info]}
  have page := PageStep.modifyTask k tid f (fun _ => rfl)
  have mem : ParentMemory k (k.modifyTask tid f) := .of_same page ⟨rfl,rfl⟩
  refine ⟨h.memory.trans mem h.allocated,h.allocated,?_,⟨h.ready.root,?_,h.ready.actions⟩,⟨h.free.files,h.free.vms⟩,h.sockets⟩
  · intro t active
    obtain ⟨i,sel,row⟩ := Option.bind_eq_some_iff.mp active
    obtain ⟨old,was,space⟩ := (page h.alloc).tasks i t row
    exact space ▸ h.caller old (by simp only [KernelData.currentTask?, show k.current = some i from sel,Option.bind_some,was])
  · rw [task?_modifyTask]
    split
    · rename_i eq; subst tid
      obtain ⟨init,row,group⟩ := Option.map_eq_some_iff.mp h.ready.init
      simp [row,group]
    · exact h.ready.init

theorem pipeSignal (target : Tid) (receiver : Task) : Acts (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  unfold Tkill.send SendSignal.killCaller
  with_reducible refine ParentAction.bind (prepare target receiver Signal.SIGPIPE (.inl rfl)) (fun d => ?_)
  cases d <;> repeat' first | with_reducible apply enqueue | with_reducible apply fatal
                            | with_reducible apply ParentAction.task | parent_packet

theorem fileSizeSignal : Acts SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first | with_reducible apply prepare _ _ Signal.SIGXFSZ (.inr rfl) | with_reducible apply enqueue
                | with_reducible apply ParentAction.curr | with_reducible apply ParentAction.task | parent_packet

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
