import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c Concrete Mallocng Musl.Stdio

set_option maxRecDepth 12000

private theorem timersOfSafe {l : Launch} {s : KernelState} (safe : Safe l.initial s l.tid l.ports) :
    Llama2c.ReachableTimersQuiet s l.tid := by
  intro fd f state deadline found timer
  rcases safe.opened fd f found with ⟨_, kin⟩ | ⟨_, kin⟩ | ⟨(kin | kin), _⟩ <;>
    rw [kin] at timer <;> contradiction

/-- An allowed, independent timer may expire while the thread is running. The physical
    kernel premises of the next cut persist, and one armed timer is consumed. -/
theorem kernelAfterExpiry {l : Launch} {s : KernelState} {file timer st} (dl tm)
    (facts : KernelFacts l s) (safe : Safe l.initial s l.tid l.ports)
    (found : s.external.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd st)
    (armed : st.timer = .armed dl) :
    KernelFacts l {s with external := expiredKernel s.external file st dl tm} := by
  have later := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm safe found target
  have used := armedCount_expired s.external file timer st dl tm found target armed
  have store : KernelStore {s with external := expiredKernel s.external file st dl tm} :=
    ⟨noKvm_expiredKernel facts.noKvm file st dl tm, facts.noHandler, facts.space, facts.process,
      facts.allocatedFiles, facts.allocatedMappings, facts.filesApart⟩
  obtain ⟨t, p, single, group, signal⟩ := facts.staged
  have kept : LaunchState.StagedKillAlone (expiredKernel s.external file st dl tm) l.tid t p :=
    ⟨single.found, single.group, single.alone, single.robust, single.outsideInit, single.children,
      single.modeled, single.external, single.notifying, single.zombies⟩
  obtain ⟨process,fs,tree,ids⟩ := openResourcesAfterExpiries
    (.expire tm found target armed (.refl _))
  obtain ⟨proc,lim,selected,limit⟩ := facts.nofileLimit
  obtain ⟨ctx,context⟩ := facts.fsContext
  exact {
    toKernelStore := store
    armedBound := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq used))) facts.armedBound
    timers := timersOfSafe later
    taskProcess := facts.taskProcess
    dataLimit := facts.dataLimit.of_currentProcess process
    nofileLimit := ⟨proc,lim,process.trans selected,limit⟩
    fsContext := ⟨ctx,fs.trans context⟩
    fileSystem := tree.trans facts.fileSystem
    idsMapped := ids.trans facts.idsMapped
    socketAbsent := facts.socketAbsent
    staged := ⟨t,p,kept,group,signal⟩
    low := facts.low
    quiet := quiet_expiredKernel facts.quiet file st dl tm }

theorem heapAfterExpiry {m E H} (h : HeapInv E m H) (file st dl tm) :
    HeapInv E (expiredKernel m file st dl tm) H :=
  ⟨h.1, ⟨h.2.1.fields, h.2.1.rw, h.2.1.ctxRW⟩,
    ⟨h.2.2.budget, h.2.2.noFile, h.2.2.regionsAnon, h.2.2.foreignMapped, h.2.2.brk⟩⟩

private theorem repAfterExpiry {m p k} (h : FileRep m p k) (file st dl tm) :
    FileRep (expiredKernel m file st dl tm) p k := by
  exact h.words h.readable h.writable h.bufRead h.bufWrite (fun _ _ _ => rfl)

private theorem linkedAfterExpiry {m : KernelData} (file st dl tm) {fs prev head}
    (h : Linked m prev head fs) : Linked (expiredKernel m file st dl tm) prev head fs := by
  induction fs generalizing prev head with
  | nil => exact h
  | cons f fs ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

private theorem descriptorAfterExpiry {m fd inode file timer st} (dl tm)
    (seen : DescriptorIs m fd (.file inode)) (found : m.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) : DescriptorIs (expiredKernel m file st dl tm) fd (.file inode) := by
  obtain ⟨table, entry, description, selected, descriptor, get, kind⟩ := seen
  exact ⟨table, entry, description, selected, descriptor, expiredKernel_static m entry.openFileId
    description get (.inl ⟨_,kind⟩) file timer st dl tm found target, kind⟩

theorem stdioAfterExpiry {l : Launch} {s : KernelState} {H file timer st} (dl tm)
    (h : StdioInv l s H) (found : s.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) :
    StdioInv l {s with external := expiredKernel s.external file st dl tm} H := by
  refine ⟨repAfterExpiry h.staticIn file st dl tm, repAfterExpiry h.staticOut file st dl tm,
    repAfterExpiry h.staticErr file st dl tm, h.references, h.threads, h.locks, h.listLock, h.listHead,
    ?_, h.input, h.eof, ProvableZdr.Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.endpoints found target,
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.cutChargeAfterExpiry dl tm h.budget, h.noFiles,
    ⟨h.rodata.access,h.rodata.byte,h.rodata.inj⟩,h.gotFdopen⟩
  obtain ⟨fs, linked, uniquePtr, uniqueKind, count, members, apart, static⟩ := h.files
  refine ⟨fs, linkedAfterExpiry file st dl tm linked, uniquePtr, uniqueKind, count, ?_, apart, static⟩
  intro f mem
  obtain ⟨kind, owns, rep, fd⟩ := members f mem
  exact ⟨kind, owns, repAfterExpiry rep file st dl tm, descriptorAfterExpiry dl tm fd found target⟩

theorem heapHereAfterExpiry {E H tp keep m rsp below above}
    (h : ProvableZdr.Llama2c.Calls.HeapHere E H tp keep m rsp below above) (file st dl tm) :
    ProvableZdr.Llama2c.Calls.HeapHere E H tp keep (expiredKernel m file st dl tm) rsp below above := by
  have sys : HeapSys (expiredKernel m file st dl tm) :=
    ⟨⟨currentQuiet_expiredKernel h.sys.ready.quiet file st dl tm,
       noKvm_expiredKernel h.sys.ready.kvm file st dl tm, h.sys.ready.noHandler⟩,
     h.sys.space, ⟨h.sys.allocated.files, h.sys.allocated.mapped⟩, h.sys.files, h.sys.process⟩
  exact ⟨h.window.of_space rfl, heapAfterExpiry h.inv file st dl tm, sys, h.errno,
    h.tpOut, h.stackOff, h.tpOff, h.errnoOff, h.auxv, h.keepOff, h.keepMapped⟩

/-- An independent expiry preserves the main stack window, saved memory,
    argument strings, and chat terminators at the same physical addresses. -/
theorem localsAfterExpiry {l H s base} (h : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocalsMem l H s base)
    (file st dl tm) :
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocalsMem l H {s with external := expiredKernel s.external file st dl tm} base := by
  have mode := h.mode
  refine ⟨?_, h.argvHigh, h.user, h.system, h.fs, h.df, h.abi, h.top,
    heapHereAfterExpiry h.heap file st dl tm, h.layout, h.noFiles, h.sentinels, ⟨h.beforeChat.empty, h.beforeChat.lineBuffer⟩,
    ⟨h.pristine.source, h.pristine.empty, h.pristine.output⟩⟩
  exact ⟨mode.injective, mode.low, mode.stack, mode.retRead, mode.retWrite, mode.pointer,
    mode.argument, mode.literal, mode.argApart, mode.litApart⟩

theorem checkpointFilesAfterExpiry {l H s base file timer st} (dl tm)
    (h : CheckpointFiles l H s base) (found : s.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) :
    CheckpointFiles l H {s with external := expiredKernel s.external file st dl tm} base :=
  ⟨h.path, descriptorAfterExpiry dl tm h.modelFd found target, h.freeFd, h.unmapped, h.zero⟩

end ProvableZdr.Llama2c.Composition.CallLegs
