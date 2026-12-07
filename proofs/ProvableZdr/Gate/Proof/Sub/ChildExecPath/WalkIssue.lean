import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Extra Extra.ChildTrack

def setupSysPcs : List Nat := [0x400190,0x4002ce,0x4002ae,0x400136,0x400255]

private theorem setup_sys_text {pc} (atPC : pc ∈ setupSysPcs) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 pc) [0x0f,0x05], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (pc - 0x400000) 2
  all_goals simp only [setupSysPcs,List.mem_cons,List.not_mem_nil,or_false] at atPC
  all_goals rcases atPC with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Save the actual entry at each setup syscall. This is the edge where
the execve pathname register becomes the pending call's first argument. -/
theorem issue {s u : KernelState} {tid i es} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (atPC : s.RIP.toNat ∈ setupSysPcs)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  let en := Syscall.entryOf (attemptState s i.bits)
  let updated := {ref.task with phase := Task.Phase.syscall en}
  let mid := Syscall.pending s tid ref.task i.bits
  have hit := TaskAt.lookup ref.toTaskAt
  have ready := old.cpu.ready ref i
  have setup := (old.cpu.cpu _ hit).2
  have code := VM.codeIn_of_space ref.selected hit rfl (old.storage.memory _ hit).1
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := by
    intro x mem
    have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
    exact code x (setup_sys_text atPC x (by rw [repr]; exact mem))
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have ran := Syscall.engineStep_syscall s tid ref.task i ref.selected hit (Procs.user_of_isUser ref.user)
    ref.spacePresent ready setup.lstar setup.sce bytes low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  change PathState mid tid
  have found : mid.external.task? tid = some updated := by simp [mid,updated,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have read (a : Nat) : taskByte mid tid a = taskByte s tid a := by
    simp only [taskByte,hit,found,Option.bind_eq_bind,Option.bind_some]; rfl
  have saved : taskResume? mid tid = some ⟨true,en.returnPoint.rip.toNat,en.context⟩ := by simp [taskResume?,found,updated]
  have reg (r : Syntax.Reg) (ne1 : r.fin.val ≠ 1) (ne11 : r.fin.val ≠ 11) : en.context.get r = s.regValue r := by
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by exact ne11.symm), Vector.getElem_set_ne _ _ (by exact ne1.symm)]
  have small := (by decide +kernel : ∀ a ∈ setupSysPcs, a + 2 < 0x401000) _ atPC
  have ip : en.returnPoint.rip.toNat = s.RIP.toNat + 2 := by
    unfold en
    rw [Syscall.entryOf_returnPoint]
    change (s.RIP + 2).toNat = _
    rw [BitVec.toNat_add_of_lt (by change s.RIP.toNat + 2 < 2^64; omega)]
    rfl
  have slot := old.stack _ (resume_live ref)
  have sp : stackPtr s = 0x4479c8 := by rw [old.stack_at ref,setupSp,ite_eq_left (by omega)]
  obtain ⟨ret,member,word⟩ := slot.2 (show s.RIP.toNat < 0x401000 by omega)
  refine ⟨⟨?_,?_,?_,fun _ _ => (old.storage.bytes _ hit).of_reads (fun _ _ _ => read _),
        fun _ _ => (old.storage.literals _ hit).of_reads (fun _ => read _)⟩,
    ⟨fun _ _ => ⟨(VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor ready) i.bits).external _,
       ⟨setup.lstar,setup.sce⟩⟩,?_⟩,?_,?_,?_,?_⟩
  · apply old.storage.memory.of_tables (u := mid) rfl rfl
    intro t h
    cases Option.some.inj (found.symm.trans h)
    exact ⟨_,hit,rfl⟩
  · intro t h space vm a m pb page cell
    cases Option.some.inj (found.symm.trans h)
    have oldPage := old.storage.isolated _ hit _ vm _ _ _ page cell
    exact ⟨oldPage.parent,oldPage.files,oldPage.allocated⟩
  · intro t h sp vm
    cases Option.some.inj (found.symm.trans h)
    exact old.storage.regions _ hit sp vm
  · intro t h
    cases Option.some.inj (found.symm.trans h)
    exact fun value => restorable_complete ((ReadyToStepAt.of_inputs ready).attemptState _) value
  · intro r shown
    cases Option.some.inj (saved.symm.trans shown)
    change en.context.get .rsp = setupSp en.returnPoint.rip.toNat ∧ _
    rw [ip,setupSp,ite_eq_left small]
    exact ⟨(reg .rsp (by decide) (by decide)).trans sp,fun _ => ⟨ret,member,fun j hj => (read _).trans (word j hj)⟩⟩
  · intro r shown
    cases Option.some.inj (saved.symm.trans shown)
    have cases_ := (by decide +kernel : ∀ a ∈ setupSysPcs, a+2 ∉ configUses ∧ a+2 ∉ pathUses ∧
      (a+2 = 0x400257 → a ∈ pathUses)) _ atPC
    constructor
    · exact fun h => (cases_.1 (ip ▸ h)).elim
    · rintro (live | ⟨_,pending⟩)
      · exact (cases_.2.1 (ip ▸ live)).elim
      · exact (reg .rdi (by decide) (by decide)).trans ((old.regs.live ref).2 (cases_.2.2 (ip ▸ pending)))

  · intro r shown
    cases Option.some.inj (saved.symm.trans shown)
    have off := (by decide +kernel : ∀ a ∈ setupSysPcs, limitInactive (a+2)) _ atPC
    have source := old.limits _ (resume_live ref)
    have atLimit (h : en.returnPoint.rip.toNat = 0x400138) : s.RIP.toNat = 0x400136 := by omega
    refine ⟨fun h => (off.1 (ip ▸ h)).elim,?_,?_⟩
    · rintro (hit | ⟨_,hit⟩)
      · exact (off.2.1 (ip ▸ hit)).elim
      · exact (reg .rdx (by decide) (by decide)).trans (source.pair (.inl (by
          change s.RIP.toNat ∈ _; rw [atLimit hit]; decide +kernel)))
    · rintro (hit | ⟨_,hit⟩)
      · exact (off.2.2 (ip ▸ hit)).elim
      · exact (reg .r10 (by decide) (by decide)).trans (source.output (.inl (by
          change s.RIP.toNat ∈ _; rw [atLimit hit]; decide +kernel)))

  · intro r shown
    cases Option.some.inj (saved.symm.trans shown)
    apply (old.args _ (resume_live ref)).frame
    · change argvDepth en.returnPoint.rip.toNat ≤ argvDepth s.RIP.toNat
      rw [ip]; exact (by decide +kernel : ∀ a ∈ setupSysPcs, argvDepth (a+2) ≤ argvDepth a) _ atPC
    · exact fun _ _ => read _
    · change en.returnPoint.rip.toNat ∈ argvUses → s.RIP.toNat ∈ argvUses ∧ _
      rw [ip]; intro use
      exact ⟨(by decide +kernel : ∀ a ∈ setupSysPcs, a+2 ∈ argvUses → a ∈ argvUses) _ atPC use,reg .rsi (by decide) (by decide)⟩
    · change en.returnPoint.rip.toNat ∈ envUses → _ ∨ (s.RIP.toNat ∈ envUses ∧ _)
      rw [ip]; intro use
      exact .inr ⟨(by decide +kernel : ∀ a ∈ setupSysPcs, a+2 ∈ envUses → a ∈ envUses) _ atPC use,reg .rdx (by decide) (by decide)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
