import LinuxUserProofs.Musl.Open
import LinuxUserProofs.VM.Open
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Open
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessLimits
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls LinuxUser.Syscalls.Files

private theorem effectCaller {k rs req} (choice : Open.Choice k rs req) :
    (Open.effect k rs req choice).kernel.currentTask? = k.currentTask? := by
  have same (g : KernelData) (sel : g.current = k.current) (tasks : g.tasks = k.tasks) :
      g.currentTask? = k.currentTask? := by unfold KernelData.currentTask? KernelData.task?; rw [sel,tasks]
  rcases Opens.effect_shape choice with quiet | ⟨g,fd,target,quiet,eq⟩
  · exact same _ quiet.current quiet.tasks
  · rw [eq]; exact same _ quiet.current quiet.tasks

/-- The PID-1 open handler has a complete resource packet. Its only remaining
filesystem obligations concern the actual pathname and resolved inode. -/
theorem openStopped_of_path
    (path : ∀ {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
      (call : KernelData.PendingSyscall s.external pid1), Engine.syscallNumber call.entry.context = 2 →
      let req := (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest
      ∀ {c : Context}, c.kernel = s.external →
        (checkUserString req.pathAddress pathMax).run c = .ok ((),c) ∧
        ∀ rs, Open.Resources.read.run c = .ok (rs,c) → LinuxUserProofs.Musl.OpenNoGap s.external rs req) :
    Stopped 2 := by
  apply openStopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨cur,row,ph⟩ := pendingSyscall_lookup call
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨⟨p,group⟩,⟨sp,vat⟩,⟨ft,fat⟩,⟨fs,hat⟩⟩ := KernelFrame.task_resources facts.tasks row
    (by simp [Task.holdsResources,Task.exitWork,ph])
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  have complete := ProcessLimits.of_source inv src _ _ group
  have has := List.all_eq_true.mp complete RLIMIT_NOFILE (by decide)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at has
  obtain ⟨lim, present⟩ := Option.isSome_iff_exists.mp has
  have known : p.limits.limit RLIMIT_NOFILE = .known lim := by
    simp [ResourceLimits.limit,Std.TreeMap.get?_eq_getElem?,present,Recorded.ofOption,Recorded.known]
  let c : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let start := {c with failedGrowths := some []}
  let a := Open.Arguments.decode (Engine.syscallArguments call.entry.context)
  let r : Open.Resources := ⟨sp,ft,fs,call.task.credentials,call.task.fileTable,lim.soft.toNat,s.external.descriptorCeilingNat⟩
  have resource : Open.Resources.read.run start = .ok (r,start) := by
    apply VM.open_resources_read s.external call.task p
    · exact caller
    · simpa only [KernelData.currentProcess?,caller,Option.bind_some] using group
    · rw [Open.nofileLimit,known]; rfl
    · simpa only [KernelData.currentSpace?,caller,Option.bind_some] using vat
    · simpa only [KernelData.currentFileTable?,caller,Option.bind_some] using fat
    · simpa only [KernelData.currentFsContext?,caller,Option.bind_some] using hat
  obtain ⟨access,rows⟩ := path inv src call nr (c := start) rfl
  -- the proofs package: `OpenNoGap` also carries the interpreter part.
  obtain ⟨prep,walk,driver,trunc,interp⟩ := rows r resource
  have run : (Open.execute a).run start = (Open.Choice.read s.external r a.toRequest >>= fun choice =>
      applyEffect (Open.effect s.external r a.toRequest choice)).run start := by
    simp only [Open.execute,Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind,resource]
    dsimp only [bind,Except.bind]
    split
    · change (checkUserString a.toRequest.pathAddress pathMax >>= _).run start = _
      rw [StateT.run_bind,access]; rfl
    · rfl
  change SafeHandlerResult ((Outcome.returns <$> growingStacks (Open.execute a)).run c)
  rw [StateT.run_map]
  rcases VM.open_choice_every_truncation (growths := some []) (cpu := Engine.cpuInfo P)
      s.external r a.toRequest prep walk driver trunc interp answers [] with ⟨err,ng,bad⟩ | ⟨choice,rest,good⟩
  · have refused : (Open.execute a).run start = .error (.input err) := by
      rw [run,StateT.run_bind,bad]; rfl
    rw [VM.growingStacks_run_refused _ c err ng refused]
    exact .input _
  · let effect := Open.effect s.external r a.toRequest choice
    let after : Context := {start with kernel := effect.kernel, answers := rest}
    have accepted : (Open.execute a).run start = .ok (effect.value,after) := by
      rw [run,StateT.run_bind,good]; rfl
    rw [VM.growingStacks_run_ok _ c after _ accepted]
    have free := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.Pid1
      ProvableZdr.Gate.Proof.Fields.Pid1.Handler.openEffect)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Fields.Pid1 ProvableZdr.Gate.Proof.Fields.Pid1.Handler.initial) src.machine)
      (Fields.Pid1.Handler.noKvmDevice_of_history inv.reached (fun e mem => (inv.edges e mem).files)) choice
    exact ⟨_,(effectCaller choice).trans caller,free.1.noKvm⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
