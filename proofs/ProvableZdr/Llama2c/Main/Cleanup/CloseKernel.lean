import ProvableZdr.Mallocng.AllocMeta.CallMem
import ProvableZdr.Llama2c.Main.Cleanup.CloseTimers
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls

private theorem kernelStored {l s k W} (was : KernelFacts l s) (h : KeptBytes s.external k W) :
    KernelFacts l {s with external:=k} := by
  apply BuildTokenizerSampler.kernelOnMain was _ h.nextPage
  obtain ⟨_,rfl⟩ := h.eq; rfl

private theorem kernelSame {l s k} (was : KernelFacts l s) (cur : s.external.current=some l.tid)
    (h : KernelKept s.external k) (mem : SameMem s.external k) :
    KernelFacts l {s with external:=k} := by
  have prior := heapSysAtCut was
  have sys := mem.heapSys prior (Musl.CallsReady.of_kernelKept prior.ready h) h.currentProcess
  apply kernelAfterKept was cur h sys
  change LaunchState.LowPages (Memory.space k)
  rw [mem.mspace]; exact was.low

private theorem kernelExpired {l s k} (was : KernelFacts l s) (cur : s.external.current=some l.tid)
    (times : TimersExpired s.external k) : KernelFacts l {s with external:=k} := by
  exact kernelSame was cur ((KernelKept.refl_of_space (was.space.imp fun _ x => x.1)).timers times) (expirySame times)

private theorem kernelPhase {l s k} (was : KernelFacts l s) (cur : s.external.current=some l.tid)
    (change_ : PhaseChanged s.external k l.tid) : KernelFacts l {s with external:=k} :=
  kernelSame was cur (.of_phase change_ cur) (phaseSame change_ cur).1

private theorem rawFields {k dst args inode} (out : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (file : Musl.Stdio.DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode)) :
    dst.sockets=k.sockets ∧ dst.notifyingChild=k.notifyingChild ∧
    dst.fsContexts=k.fsContexts ∧ dst.hostFacts=k.hostFacts := by
  obtain ⟨table,slot,f,selected,descriptor,opened,target⟩ := file
  cases out with
  | @closed task tab e taskAt tabAt atFd _ _ =>
    obtain rfl := Option.some.inj (tabAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans descriptor)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files,nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId=some f := opened
    by_cases held : mid.openFileHeld e.openFileId=true
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)=mid from rfl, held,ite_true]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)=mid from rfl, held]
      change (releasedFileResources mid e.openFileId).sockets=_ ∧ _
      simp only [releasedFileResources,releaseDriver_noKvm safe e.openFileId,seen,target,OpenTarget.testPipe]
      exact ⟨rfl,rfl,rfl,rfl⟩

private theorem rawKernel {l s dst args inode} (was : KernelFacts l s) (cur : s.external.current=some l.tid)
    (out : CloseOutcome s.external args 0 dst) (nk : NoKvm s.external)
    (file : Musl.Stdio.DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode)) :
    KernelFacts l {s with external:=dst} := by
  obtain ⟨current,tasks,spaces,backing⟩ := out.kept nk
  obtain ⟨sockets,notify,contexts,host⟩ := rawFields out nk file
  obtain ⟨procs,files,_⟩ := close_outcome_resources nk out
  have selected : dst.currentTask?=s.external.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [current,tasks]
  have mem : SameMem s.external dst := ⟨by
    unfold KernelData.currentSpace? KernelData.space?; rw [selected,spaces],backing,files⟩
  obtain ⟨ready,proc,_⟩ := afterClose out (heapSysAtCut was).ready
  have sys := mem.heapSys (heapSysAtCut was) ready proc
  have quiet : Quiet dst := was.quiet.of_tasks tasks
  have fs : dst.currentFsContext?=s.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?; rw [selected,contexts]
  refine ⟨⟨sys.ready.kvm,sys.ready.noHandler,sys.space,sys.process,sys.allocated.1,sys.allocated.2,sys.files⟩,
    Nat.le_trans (CloseOutcome.armedCount nk out) was.armedBound,rawQuiet cur out nk file was.timers,
    ?_,was.dataLimit.of_currentProcess proc,?_,?_,files.trans was.fileSystem,?_,?_,?_,?_,quiet⟩
  · intro task hit; apply was.taskProcess task; unfold KernelData.task? at hit ⊢; rwa [tasks] at hit
  · change ∃ group limit, dst.currentProcess?=some group ∧ _; rw [proc]; exact was.nofileLimit
  · change ∃ ctx, dst.currentFsContext?=some ctx; rw [fs]; exact was.fsContext
  · change dst.hostFacts.fileIdentitiesMapped=_; rw [host]; exact was.idsMapped
  · intro id; change dst.socket? id=none; unfold KernelData.socket?; rw [sockets]; exact was.socketAbsent id
  · obtain ⟨task,group,one,status,signal⟩ := was.staged
    refine ⟨task,group,⟨?_,?_,?_,one.robust,one.outsideInit,?_,one.modeled,one.external,notify.trans one.notifying,
      one.zombies.of_processes procs⟩,status,signal⟩
    · change dst.tasks.get? l.tid=_; rw [tasks]; exact one.found
    · change dst.processes.get? task.process=_; rw [procs]; exact one.group
    · change dst.tasks.toList=_; rw [tasks]; exact one.alone
    · unfold KernelData.childrenOf; rw [procs]; exact one.children
  · change LaunchState.LowPages (Memory.space dst); rw [mem.mspace]; exact was.low

/-- Both timer histories, the syscall phases and the successful regular-file
    close preserve the kernel facts required at the next destructor entry. -/
theorem RegularSteps.kernel {l s v k inode} (steps : RegularSteps v s.external k inode)
    (was : KernelFacts l s) (cur : s.external.current=some l.tid) : KernelFacts l {s with external:=k} := by
  obtain ⟨tid,cp,initial,site,dst,resume,middle,cpCur,pre,before,issue,nk,file,out,back,after_,last,stored,times⟩ := steps
  have storedCur {a b W} (h : KeptBytes a b W) : b.current=a.current := by obtain ⟨_,rfl⟩ := h.eq; rfl
  obtain rfl := Option.some.inj (cpCur.symm.trans ((storedCur pre).trans cur))
  let at_ (m : KernelData) : KernelState := {s with external:=m}
  have first : KernelFacts l (at_ cp) := kernelStored was pre
  have init : KernelFacts l (at_ initial) := kernelExpired (s:=at_ cp) first cpCur before
  have issued : KernelFacts l (at_ site) :=
    kernelPhase (s:=at_ initial) init (before.memory.2.2.1.trans cpCur) issue
  have siteCur := issue.current.trans (before.memory.2.2.1.trans cpCur)
  have closed : KernelFacts l (at_ dst) := rawKernel (s:=at_ site) issued siteCur out nk file
  have dstCur := (out.kept nk).1.trans siteCur
  have resumed : KernelFacts l (at_ resume) := kernelPhase (s:=at_ dst) closed dstCur back
  have resumeCur := back.current.trans dstCur
  have mid : KernelFacts l (at_ middle) := kernelExpired (s:=at_ resume) resumed resumeCur after_
  have last_ : KernelFacts l (at_ last) := kernelStored (s:=at_ middle) mid stored
  exact kernelExpired (s:=at_ last) last_ ((storedCur stored).trans (after_.memory.2.2.1.trans resumeCur)) times

end ProvableZdr.Llama2c.Main.Cleanup.Close
