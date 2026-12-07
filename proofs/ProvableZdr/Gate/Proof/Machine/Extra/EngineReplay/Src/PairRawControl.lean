import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairWriteControl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairReadControl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloCopies
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem startup {j tid t e answers r} (site : StartupCall.Pending j tid t e) (call : StartupCall e)
    (ran : Syscalls.execute j.external (Engine.syscallNumber e.context) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok r) : SetterFrame j.external r.kernel := by
  have eq := StartupCall.execute site call answers
  rw [VM.syscallNumber_eq,eq] at ran
  split at ran <;> try contradiction
  cases ran
  have set (next : Task) (view : taskSignalView next = taskSignalView t) :
      SetterFrame j.external (j.external.setTask tid next) := by
    refine ⟨fun who => ?_,fun _ => rfl⟩
    rw [task?_setTask]
    split
    · rename_i same
      subst who
      simp [site.found,view]
    · rfl
  cases call with
  | setTid => exact set _ rfl
  | setFS => apply set; simp [StartupCall.task,taskSignalView,Task.exitWork,site.phase]
  | refusedFS => exact .refl _

private theorem ioctl {j tid t e sink raw answers cpu r} (site : SinkCallSite j tid t e sink)
    (ran : Syscalls.execute j.external 16 raw answers cpu = .ok r) : SetterFrame j.external r.kernel := by
  have files : SoloFileRows tid j.external := by
    intro task table fd slot f found tab desc opened
    exact site.plain fd f (by simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,found,tab,desc,opened,Option.bind_some])
  let ready (k : KernelData) := k.current = some tid ∧ SoloFileRows tid k
  have grow (k id start count perm kind) (old : ready k) : ready (StackGrowth.grow k id start count perm kind) := by
    unfold StackGrowth.grow
    split <;> exact old
  apply ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.site_dispatch)
    (site := ready) (op := fun raw => Ioctl.execute (.decode raw)) (ok := fun _ => True) rfl grow
    (fun {ctx last v} f body => ?_) ⟨site.pending.current,files⟩ ran).1
  obtain ⟨same,_⟩ := Copies.soloIoctlBody _ f.1 f.2 body
  exact ⟨same ▸ .refl _,trivial⟩

/-- None of the allowed returning or blocking calls changes an exit commitment or
queues a fatal signal. A write's SIGPIPE alternative is excluded by the sink reader. -/
theorem ordinaryFrame {h j w i q run joint b req weights loaded past s jt st e answers r}
    (safe : Llama2c.PrefixConfined engineElf) (inv : Invariant installed h j w) (src : SourceFacts h j)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (ordinary : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_exit_group)
    (ran : Syscalls.execute j.external (Engine.syscallNumber e.context) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok r) : SetterFrame j.external r.kernel := by
  have safePrefix := safe _ _ _ _ _ _ _ _ launch.2.1
  have prior := source.live jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  have jointSite := jointSinkSite inv src rec cur launch site safePrefix pre.history.admitted prior
  rcases Copies.soloNumbers site.call.args with read | write | exit | opn | close | io | arch | basic
  · have files : SinkFrame.Descriptors j.external run.sink := SinkFrame.Descriptors.ofSite jointSite
    exact reads @files read ran
  · have pipe := outputDescriptor inv src rec cur launch safePrefix pre source site write
    rcases write with n | n
    · exact (write_pipe_dispatch pipe (n ▸ ran)).1
    · exact (writev_pipe_dispatch pipe (n ▸ ran)).1
  · exact (ordinary (congrArg BitVec.toNat exit)).elim
  · obtain ⟨tasks,_,_,procs,_⟩ := Files.open_dispatch_process_tables (opn ▸ ran)
    exact .of_tables tasks procs
  · have tables := (ProcOpen.close_dispatch_frames src.machine.sockets (close ▸ ran)).1
    exact .of_tables (congrArg Prod.snd tables) (congrArg (fun t => t.1.1) tables)
  · exact ioctl jointSite (io ▸ ran)
  · have nr := (VM.syscallNumber_eq _).symm.trans arch.1
    by_cases bound : (Engine.syscallArguments e.context).arg2.toNat < Memory.Range.taskSize
    · exact startup site.joint (.setFS nr arch.2 bound) ran
    · exact startup site.joint (.refusedFS nr arch.2 (Nat.le_of_not_lt bound)) ran
  · rcases basic with n | n | n | n | n | n
    · exact (SetterFrame.Seek.dispatch_all (n ▸ ran)).1
    · exact (SetterFrame.MmapCall.dispatch (n ▸ ran)).1
    · exact (SetterFrame.VirtualMemory.dispatch (.inl n) ran).1
    · exact (SetterFrame.VirtualMemory.dispatch (.inr (.inl n)) ran).1
    · exact (SetterFrame.VirtualMemory.dispatch (.inr (.inr n)) ran).1
    · exact startup site.joint (.setTid ((VM.syscallNumber_eq _).symm.trans n)) ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.PairControl
