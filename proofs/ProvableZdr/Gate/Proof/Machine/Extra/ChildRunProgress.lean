import ProvableZdr.Gate.Proof.Machine.Extra.ChildWord
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionIssue

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open X86.Machine LinuxUser.Machine LinuxUserProofs.Platform

/-- Physical instruction premises shared by child gap, trap and issue-site
classification. They apply to the selected task's address space. -/
inductive MeasuredRun (s : KernelState) (i : StepInputs) : Prop where
  | ordinary (row : FastEffectSite) : s.RIP = row.pc →
      CodeIn (codeRange row.pc row.bytes) s → row.pre (attemptState s i.bits) →
      ReadyToStepAt i.tsc i.pageFaultPresent s → MeasuredRun s i
  | syscall : ReadyToStepAt i.tsc i.pageFaultPresent s → VM.SyscallSetup s →
      CodeAt s.external s.RIP [0x0f,0x05] → s.RIP.toNat + 2 ≤ LinuxUserProofs.Memory.userLimit → MeasuredRun s i

/-- Execute a measured ordinary instruction or SYSCALL at the attempt
layer, before trap processing or syscall entry can change the task row. -/
theorem MeasuredRun.attempt {s i tid} (row : MeasuredRun s i) (ref : KernelData.UserExecution s.external tid) :
    ∃ u, Attempt.run P s ref i = .completed u ∨ Attempt.run P s ref i = .syscall u := by
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  cases row with
  | ordinary site pc code pre ready =>
    have start := ready.attemptState i.bits
    obtain ⟨u,ran,next,eff⟩ := site.model i.tsc i.pageFaultPresent _ start code pre
    obtain ⟨back,keep⟩ := eff.agrees.grow
    obtain ⟨bytes,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP site.bytes) s from pc ▸ code)
      (refusalFree_ne_nil site.free) site.short
    exact ⟨u,.inl (run_of_step P s u ref i (ReadyToStep.model (s := s) ready).cpl
      (refusal_of_codeAt s _ site.free bytes low) ran (classify_of_ready ref next (SameTasks.of_backing keep)))⟩
  | syscall ready setup code low =>
    have start : ReadyToStep s := ready
    let u := Syscall.afterSyscall (attemptState s i.bits)
    have ran := Syscall.syscall_step i.tsc i.pageFaultPresent (attemptState s i.bits)
      (ready.attemptState i.bits) setup.lstar setup.sce code low
    have quiet : debugPending u = false := by
      change debugPending s = false
      simp [debugPending,start.ready.singleStep,start.ready.breakpoint,start.ready.busLock,start.ready.taskSwitch]
    have classify : Attempt.classify tid u = .syscall u := by
      have cpl : u.CPL = 0 := rfl
      have ip : u.RIP = syscallEntry := setup.lstar
      have selected : u.external.current = some tid := ref.selected
      have found : u.external.task? tid = some ref.task := TaskAt.lookup ref.toTaskAt
      have phase : ref.task.phase = .user := Procs.user_of_isUser ref.user
      simp [Attempt.classify,selected,found,phase,cpl,ip,quiet]
    refine ⟨u,.inr ?_⟩
    unfold Attempt.run
    simp only [start.model.cpl,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    unfold Attempt.runRestarting
    simp only [refusal_of_codeAt s [0x0f,0x05] (by decide) code low]
    erw [ran]
    simp only [← show u = Syscall.afterSyscall (attemptState s i.bits) from rfl, classify]

/-- A modeled integer exception has a synchronous signal. For a page
fault only its own mapping matters for the ambiguous past-EOF check. -/
theorem integer_trap {s : KernelState} {task : Task} {trap : Trap}
    (vector : trap.vector ∈ ([0,1,3,6,11,12,13,14,17] : List Nat))
    (mapping : trap.vector = 14 → ∀ m, s.external.mappingAt? task.space trap.cr2.toNat = some m →
      m.pastEnd = false ∨ s.external.pastEndMayBeMapped m = false) :
    Signal.pastEndGap s.external task trap = false ∧
      ∃ sig, (if Signal.pastEndFault s.external task trap then some Signal.SIGBUS else Signal.trapSignal trap s) = some sig := by
  have gap : Signal.pastEndGap s.external task trap = false := by
    by_cases page : trap.vector = 14
    · cases found : s.external.mappingAt? task.space trap.cr2.toNat with
      | none => simp [Signal.pastEndGap,found]
      | some m =>
        rcases mapping page m found with inside | known
        · simp [Signal.pastEndGap,Signal.pastEndFault,found,inside]
        · simp [Signal.pastEndGap,found,known]
    · simp [Signal.pastEndGap,Signal.pastEndFault,Trap.is,PF_Exception,page]
  refine ⟨gap,?_⟩
  split
  · exact ⟨_,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at vector
    rcases vector with eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
      simp [Signal.trapSignal,Trap.is,eq,DE_Exception,DB_Exception,Trap.BP_Exception,UD_Exception,
        NP_Exception,SS_Exception,AC_Exception,GP_Exception,PF_Exception]

end ProvableZdr.Gate.Proof.Extra.ChildTrack
