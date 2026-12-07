import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedQuery
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite
import ProvableZdr.Gate.TraceProofs.PrefixReplies

/-! # `ioctl(1, TIOCGWINSZ)` at a reached site, with no site input

The main proof's `ioctl_handler` asks for the two pipe sites of descriptor 1 (`QuerySites`): an open
pipe description on each machine, not opened with `O_PATH`. At a reached site both are theorems.

* Descriptor 1 of the standalone machine is open and names the output pipe (`soloStdout`).
* The model answers `TIOCGWINSZ` on a pipe opened with `O_PATH` with a gap. The prefix theorem
  excludes a standalone gap, so the standalone description lacks `O_PATH`.
* The site compares descriptor targets (`ReplyFdTargets`), and the open-file agreement equates
  the status flags, so the joint description is the joint output pipe and lacks `O_PATH` too. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Machine
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- The descriptor context behind a resolved descriptor of the pending task. -/
theorem descriptorContextOf {k : KernelState} {tid t e fd f} (pending : StartupCall.Pending k tid t e)
    (found : descriptorFile? k tid fd = some f) :
    ∃ table, k.external.currentFileTable? = some table ∧
      ∃ d : DescriptorContext k.external table, d.descriptor = fd ∧ d.openFile = f := by
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tr,entry,slot,opened⟩ := found
  exact ⟨table,by simp [KernelData.currentFileTable?,KernelData.currentTask?,pending.current,pending.found,tr],
    ⟨fd,entry,f,slot,opened⟩,rfl,rfl⟩

/-- `TIOCGWINSZ` on a pipe description opened with `O_PATH` is outside the model. -/
private theorem winsizePathGap (ctx : Context) {raw : RawArguments} {table}
    (files : ctx.kernel.currentFileTable? = some table) (d : DescriptorContext ctx.kernel table)
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) {id} (pipe : d.openFile.target = .pipe id)
    (path : d.openFile.hasFlag OpenFlags.O_PATH = true)
    (request : (raw.arg2.setWidth 32).setWidth 64 = Ioctl.TIOCGWINSZ) :
    (Ioctl.execute (Ioctl.Arguments.decode raw)).run ctx =
      .error (.gap "ioctl on a pipe outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile") := by
  have tables : getFileTable.run ctx = pure (table,ctx) := by
    simp [getFileTable, StateT.run_bind, files]
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = pure (some d,ctx) := by
    cases d with
    | mk n e f entry known => exact VM.descriptorContext_run _ _ _ _ _ _ entry known
  simp only [Ioctl.execute, Ioctl.Arguments.decode, StateT.run_bind, StateT.run_get, pure_bind, tables, fd,
    lookup, path, request, Bool.false_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    FileOperations.ioctl, pipe]
  rfl

/-- At a pending `ioctl(TIOCGWINSZ)` of the standalone machine, a pipe description behind the
descriptor was not opened with `O_PATH`: the model gap would contradict the prefix theorem. -/
theorem soloWinsizeOpened {loaded past} {s : KernelState} {tid st e table}
    (safe : Llama2c.PrefixSafe loaded tid soloPorts) (solo : StartupCall.Pending s tid st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (number : e.context.get .rax &&& 0xffffffff = Ioctl.number)
    (request : ((Engine.syscallArguments e.context).arg2.setWidth 32).setWidth 64 = Ioctl.TIOCGWINSZ)
    (files : s.external.currentFileTable? = some table) (d : DescriptorContext s.external table)
    (fd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = d.descriptor) {id}
    (pipe : d.openFile.target = .pipe id) : d.openFile.hasFlag OpenFlags.O_PATH = false := by
  cases path : d.openFile.hasFlag OpenFlags.O_PATH with
  | false => rfl
  | true =>
    let ctx : Context := ⟨s.external,[],[],none,profileCpu⟩
    have ran := winsizePathGap {ctx with failedGrowths := some []} files d fd pipe path request
    have stop := growingStacks_run_error _ ctx _ ran (by intro _ _ _ _; nofun)
    have failure : Syscalls.execute s.external Ioctl.number (Engine.syscallArguments e.context) [] profileCpu =
        .error (.gap "ioctl on a pipe outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile") :=
      runOutcome_release_error _ _ _ _ stop
    obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of solo.current solo.found solo.phase
    apply False.elim (no_gap_after_prefix safe hist live (.reply [])
      (.feature "ioctl on a pipe outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile") ?_)
    simp only [Engine.step,solo.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
      Engine.replySyscall,Engine.seccompVerdict,task,solo.filters,entry,syscallNumber_eq,number,failure,
      Step.Result.ofStop]

/-- The two pipe sites of descriptor 1 at a reached `ioctl(1, TIOCGWINSZ)` site. -/
theorem ioctlSitesAt {b req weights run loaded j s jt st e past} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_ioctl)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    Nonempty (PipeQuerySite j.external (Engine.syscallArguments e.context)) ∧
      Nonempty (PipeQuerySite s.external (Engine.syscallArguments e.context)) := by
  have args := site.call.args
  rw [nr] at args
  change ((Engine.syscallArguments e.context).arg1 == 1 &&
    (Engine.syscallArguments e.context).arg2 == Llama2c.TIOCGWINSZ) = true at args
  have one : (Engine.syscallArguments e.context).arg1 = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp args).1
  have cmd : (Engine.syscallArguments e.context).arg2 = Llama2c.TIOCGWINSZ :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp args).2
  have request : ((Engine.syscallArguments e.context).arg2.setWidth 32).setWidth 64 = Ioctl.TIOCGWINSZ := by
    rw [cmd]; rfl
  have fdOne : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 1 := by rw [one]; rfl
  have mask : e.context.get .rax &&& 0xffffffff = Ioctl.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have alive : st.exitWork = none := by simp [Task.exitWork,site.solo.phase]
  obtain ⟨sf,sl,starget⟩ := Option.map_eq_some_iff.mp
    (soloStdout replies launch safe hist live site.solo.found alive)
  have target := site.targets 1 (by decide)
  rw [sl,Option.map_some] at target
  obtain ⟨jf,jl,eq⟩ := Option.map_eq_some_iff.mp target
  have jtarget : jf.target = .pipe run.sink := by
    have sink : jointTarget run (.pipe soloPorts.sink) = .pipe run.sink := by simp [jointTarget,soloPorts]
    simpa only [starget,sink] using eq
  have status : jf.status = sf.status := by
    have jrow := jl
    have srow := sl
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff] at jrow srow
    obtain ⟨ja,jtbl,je,jslot,jfile⟩ := jrow
    obtain ⟨sb,stbl,se,sslot,sfile⟩ := srow
    exact (site.files.agree site.joint.found site.solo.found jtbl stbl jslot sslot jfile sfile).2
  obtain ⟨stab,sfiles,sd,sfd,sfile⟩ := descriptorContextOf site.solo sl
  obtain ⟨jtab,jfiles,jd,jfd,jfile⟩ := descriptorContextOf site.joint jl
  have sopen : sd.openFile.hasFlag OpenFlags.O_PATH = false :=
    soloWinsizeOpened (safe _ _ _ _ _ _ _ _ launch.2.1) site.solo hist live mask request sfiles sd
      (fdOne.trans sfd.symm) (sfile ▸ starget)
  have jopen : jd.openFile.hasFlag OpenFlags.O_PATH = false := by
    rw [sfile] at sopen
    rw [jfile]
    simpa only [OpenFile.hasFlag,status] using sopen
  exact ⟨⟨⟨jtab,jfiles,jd,fdOne.trans jfd.symm,run.sink,jfile ▸ jtarget,jopen⟩⟩,
    ⟨⟨stab,sfiles,sd,fdOne.trans sfd.symm,soloPorts.sink,sfile ▸ starget,sopen⟩⟩⟩

/-- `ioctl` at a reached site. -/
theorem ioctlHandlerSrc {b req weights run loaded} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) : ReplyHandlerSrc run loaded Llama2c.SYS_ioctl := by
  intro j s jt st e answers finish events past site nr hist live actual
  obtain ⟨⟨a⟩,⟨c⟩⟩ := ioctlSitesAt replies launch safe site nr hist live
  exact ioctlReplyAt launch ready site.toChildSyscallSite nr a c hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
