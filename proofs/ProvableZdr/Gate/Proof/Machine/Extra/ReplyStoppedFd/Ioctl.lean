import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ParentRead
import ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem ioctlStopped_of_handler
    (safe : HandlerAt 16 (fun raw => growingStacks (Ioctl.execute (.decode raw)))) :
    Stopped 16 :=
  stopped_of_handler rfl safe

private def logged (k : KernelData) (request : List UInt8) : KernelData :=
  {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}

private theorem afterLog {k : KernelData} {α : Type} (req : List UInt8) (op : Unit → SysM α)
    (tail : FailedAttempt (logged k req) (op ())) :
    FailedAttempt k (modifyKernel (logged · req) >>= op) := by
  intro c frame scope why bad
  let mid := {c with kernel := logged c.kernel req}
  have eq : (op ()).run mid = .error why := bad
  have held : sameExceptBacking (logged k req) mid.kernel := by
    change logged c.kernel req = {logged k req with backing := c.kernel.backing}
    rw [show c.kernel = _ from frame]
    rfl
  have stopped := tail mid held scope why eq
  exact ⟨⟨stopped.quiet,stopped.upper⟩,stopped.packet⟩

private theorem failedInvalid {k : KernelData} {α : Type} :
    FailedAttempt k (throw (.input .invalid) : SysM α) := by
  intro c frame scope why bad
  cases bad
  exact ⟨⟨.input _,fun _ _ _ _ h => by cases h⟩,fun _ _ _ _ h => by cases h⟩

/-- lean-x86: the device's reply is decoded by `Nsm.Choice.read`, which reads one answer and
returns a permitted failure or a fitting response, or stops on an invalid packet. -/
private theorem choiceStep {k : KernelData} (capacity : Nat) : WriteStep k (Nsm.Choice.read capacity) :=
  AttemptRead.liftStep fun g _ => by
    have next := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
      ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) g
    unfold Nsm.Choice.read
    refine ReadStep.of_bind next (fun a => ?_)
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.of_pure
      | with_reducible apply ReadStep.of_invalid
      | with_reducible refine ReadStep.of_bind (ReadStep.of_invalid _) (fun _ => ?_)
      | with_reducible refine ReadStep.of_bind (ReadStep.of_pure _ _) (fun _ => ?_)
      | split

private theorem nsmAttempt {k : KernelData} {t sp} (caller : k.currentTask? = some t)
    (sid : t.space = ⟨0⟩) (space : k.currentSpace? = some sp)
    (regions : ParentRegions k) (pages : WriterPages k) (address : BitVec 64) :
    FailedAttempt k (Nsm.ioctl Nsm.NSM_IOCTL_RAW address) := by
  unfold Nsm.ioctl
  simp (config := {decide := true}) only [ite_false]
  refine FailedAttempt.before (AttemptRead.userBytes regions caller sid space _ _) ?_
  rintro (_ | raw)
  · exact FailedAttempt.ret _
  dsimp only
  split
  · exact FailedAttempt.ret _
  refine FailedAttempt.before (AttemptRead.userBytes regions caller sid space _ _) ?_
  rintro (_ | req)
  · exact FailedAttempt.ret _
  dsimp only
  apply afterLog req
  have loggedCaller : (logged k req).currentTask? = some t := caller
  have loggedSpace : (logged k req).currentSpace? = some sp := space
  have loggedPages : WriterPages (logged k req) := ⟨pages.anonymous,pages.disjoint⟩
  apply FailedAttempt.before (choiceStep _)
  intro choice
  cases choice <;> try dsimp only
  all_goals repeat' first
    | with_reducible apply FailedAttempt.ret
    | with_reducible apply failedInvalid
    | with_reducible refine FailedAttempt.before (AttemptRead.bytes loggedPages loggedCaller sid loggedSpace _ _ _) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.liftStep (fun g _ => ReadStep.of_invalid g)) (fun _ => ?_)
    | split

private theorem nsmHandler {c : Context} (a : Ioctl.Arguments) {tab entry file}
    (table : c.kernel.currentFileTable? = some tab)
    (fd : tab.descriptors.get? a.descriptor.toNat = some entry)
    (opened : c.kernel.openFiles.openFiles.get? entry.openFileId = some file)
    (kind : file.target = .driver (.nsm 2)) (path : file.hasFlag Syscalls.Files.OpenFlags.O_PATH = false)
    (cmd : a.request.setWidth 64 = Nsm.NSM_IOCTL_RAW) :
    (Ioctl.execute a).run c = (Outcome.returns <$> Nsm.ioctl Nsm.NSM_IOCTL_RAW a.argument).run c := by
  have got : getFileTable.run c = pure (tab,c) := by
    simp only [getFileTable,StateT.run_bind,StateT.run_get,pure_bind,table]; rfl
  have lookup := VM.descriptorContext_run c.kernel tab a.descriptor.toNat entry file c fd opened
  simp only [Ioctl.execute,StateT.run_bind,StateT.run_get,pure_bind,got,lookup, path, Bool.and_false,
    Bool.false_eq_true,ite_false,Syscalls.Files.FileOperations.ioctl,kind,cmd]
  rfl

theorem ioctlStopped : Stopped 16 := by
  apply ioctlStopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨cur,atTask,ph⟩ := pendingSyscall_lookup call
  let a := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  obtain ⟨tab,atTable,d,fd,kind,path⟩ := src.machine.fds.nsmIoctl.1 call nr rfl
  have slot : tab.descriptors.get? a.descriptor.toNat = some d.entry := fd ▸ d.descriptorPresent
  obtain ⟨_,_,regs,_⟩ := src.machine.pid1Ctx.pending atTask ph
  have cmd32 : a.request = 0xc0200a00 := regs.ioctl (by rw [nr]; rfl)
  have cmd : a.request.setWidth 64 = Nsm.NSM_IOCTL_RAW := by rw [cmd32]; rfl
  let ctx : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  have same {c : Context} (growth : KernelFrame.Grows s.external c.kernel) :
      (Ioctl.execute a).run c = (Outcome.returns <$> Nsm.ioctl Nsm.NSM_IOCTL_RAW a.argument).run c := by
    have keep := CopyGrowth.kernel_after_growth growth
    apply nsmHandler a (tab := tab) (entry := d.entry) (file := d.openFile)
    · rw [keep]; exact atTable
    · exact slot
    · rw [keep]; exact d.openFilePresent
    · exact kind
    · exact path
    · exact cmd
  change SafeHandlerResult ((growingStacks (Ioctl.execute a)).run ctx)
  cases result : (growingStacks (Ioctl.execute a)).run ctx with
  | error why =>
    obtain ⟨_,facts⟩ := src.machine.procs
    obtain ⟨_,⟨start,atStart⟩,_,_⟩ := KernelFrame.task_resources facts.tasks atTask
      (by simp [Task.holdsResources,Task.exitWork,ph])
    have sid := inv.endpoint.refined.machine.images.taskSpace _ atTask
    have one (k : KernelData) (xs : List Answer) (growth : KernelFrame.Grows s.external k)
        (err : Stop) (bad : (Ioctl.execute a).run {ctx with kernel := k,answers := xs,failedGrowths := some []} = .error err) :
        ReadStop k {ctx with kernel := k,answers := xs,failedGrowths := some []} err := by
      let c := {ctx with kernel := k,answers := xs,failedGrowths := some []}
      have failed := (same (c := c) growth).symm.trans bad
      rw [StateT.run_map] at failed
      cases raw : (Nsm.ioctl Nsm.NSM_IOCTL_RAW a.argument).run c with
      | ok pair => rw [raw] at failed; cases failed
      | error stop =>
        rw [raw] at failed
        cases failed
        have caller := ReplyCopy.current_of_growth growth call
        obtain ⟨sp,found⟩ := Option.isSome_iff_exists.mp ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
          ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space) growth (Option.isSome_iff_exists.mpr ⟨_,atStart⟩))
        have space : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,caller,found]
        exact nsmAttempt caller sid space (ParentRegions.of_growth src growth)
          (WriteStep.pages_after_growth inv growth) _ c rfl (by intro nope; cases nope) _ raw
    exact retry_stop (ctx := ctx) (fun k a e g bad => (one k a g e bad).quiet)
      (fun k a sid start n left g bad =>
        ⟨(one k a g _ bad).packet _ _ _ _ rfl,(one k a g _ bad).upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    have finish {o : Outcome} {k : KernelData} :
        (∃ t, k.currentTask? = some t ∧ VM.NoKvm k) → SafeHandlerResult (.ok (o,{last with kernel := k})) := by
      intro ok; cases o <;> first | exact ok | trivial
    apply finish
    apply KernelFrame.stack_retries (Q := fun _ k => ∃ t, k.currentTask? = some t ∧ VM.NoKvm k) _ result
    intro c last out growth ran
    rw [same growth,StateT.run_map] at ran
    cases body : (Nsm.ioctl Nsm.NSM_IOCTL_RAW a.argument).run c with
    | error why => rw [body] at ran; cases ran
    | ok pair =>
      obtain ⟨val,next⟩ := pair
      rw [body] at ran
      cases ran
      have caller := ReplyCopy.current_of_growth growth call
      have frame := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.nsm_copy) c.kernel call.task caller Nsm.NSM_IOCTL_RAW a.argument
        (ReplyCopy.Frame.refl ..) body
      refine ⟨call.task,?_,frame.noKvm growth src.machine.pid1.noKvm⟩
      change next.kernel.currentTask? = _
      rw [frame.kernel]; exact caller

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
