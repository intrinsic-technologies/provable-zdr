import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitControl

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem wrapper_rows {s u tid i es addr line} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : Rows s tid)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  have view := live_frame ref same
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  by_cases isLimit : line.svc = .limit
  · have before : addr ∈ ChildService.limit.wrapper.pcs := isLimit ▸ line.source
    have atSource : (live s).pc ∈ ChildService.limit.wrapper.pcs := by change s.RIP.toNat ∈ _; rw [pc]; exact before
    have atTarget : (live u).pc ∈ ChildService.limit.wrapper.pcs := by
      change u.RIP.toNat ∈ _; rw [next]; exact isLimit ▸ line.inside
    obtain ⟨c,bytes,caller⟩ := (old _ (resume_live ref)).wrapper atSource
    have moved := limit_caller_line found before (caller.caller (resume_live ref)) ref pc i same next eff
    exact .wrapperOnly atTarget (bytes_transfer (fun _ => by simp only [taskByte,same]) bytes) (moved _ view atTarget)
  · apply Row.off
    change Off u.RIP.toNat
    rw [next]
    have inactive (svc : ChildService) (away : svc ≠ .limit) :
        ∀ a ∈ svc.wrapper.pcs, offPc a = true := by cases svc <;> first | contradiction | decide +kernel
    exact off_of_check (inactive _ isLimit _ line.inside)

theorem issue_rows {s u tid p j i es} (svc : ChildService) (held : Holds rules tid p (svc.region.phase j) s)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Rows s tid) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have image := (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have setup := (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2
  obtain ⟨ran,_,_,_,_,_,_⟩ := service_issue svc held facts.serviceNumbers facts.reporterFd facts.reporterReturn
    ref image i (path.cpu.ready ref i) setup pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s tid ref.task i.bits
  have found : u.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [u,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have view : taskResume? u tid = some (entryView en) := by simp [taskResume?,found,entryView]
  have ip : (entryView en).pc = svc.wrapper.sys + 2 := by
    unfold entryView en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    rw [show s.RIP = BitVec.ofNat 64 svc.wrapper.sys from BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))]
    cases svc <;> rfl
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  by_cases isLimit : svc = .limit
  · subst svc
    have atSrc : (live s).pc ∈ ChildService.limit.wrapper.pcs := by change s.RIP.toNat ∈ _; rw [pc]; decide
    have atDst : (entryView en).pc ∈ ChildService.limit.wrapper.pcs := by rw [ip]; decide
    obtain ⟨c,bytes,caller⟩ := (old _ (resume_live ref)).wrapper atSrc
    have access : VM.AccessOk s.external .read 0x447bb0 16 := by
      apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
        (p := (0x447bb0 : BitVec 64))
      refine ⟨by decide,path.storage.memory.access ref _ (.inl rfl) ?_⟩
      intro n hn
      exact (by decide +kernel : ∀ v : Fin 16, Pid1BssAddress (0x447bb0 + v.val)) ⟨n,hn⟩
    obtain ⟨v,run,after_,_⟩ := limit_wrapper_step c 0x447bb0 held facts.serviceNumbers facts.reporterFd
      facts.reporterReturn (caller.caller (resume_live ref)) access ref (user_execution_lookup ref) image i
      (path.cpu.ready ref i) atSrc (by rw [pc]; decide) (fun _ => setup)
    have eq := (Step.Result.next.inj (ran.symm.trans run)).1
    subst v
    have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,found,TaskAt.lookup ref.toTaskAt,Option.bind_eq_bind,Option.bind_some]
      rfl
    exact .wrapperOnly atDst (bytes_transfer reads bytes) (after_ _ view atDst)
  · apply Row.off
    rw [ip]
    have away (k : ChildService) (ne : k ≠ .limit) : offPc (k.wrapper.sys + 2) = true := by
      cases k <;> first | contradiction | decide +kernel
    exact off_of_check (away svc isLimit)

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
