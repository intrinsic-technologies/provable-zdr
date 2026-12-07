import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupContinuation

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86 X86.Helpers X86Proofs

/-- The RET after the first dup2 leads to TEST and then to the conditional
reporter branch. Re-selecting the child or delivering a network event preserves the CPU. -/
inductive FirstDupCheck (tid : Tid) : List Edge → KernelState → Prop where
  | ret {h s u i es} : FirstDupReturn tid h s → KernelData.UserExecution s.external tid →
      FirstDupCheck tid (h ++ [⟨s,.run i,u,es⟩]) u
  | test {h s u i es} : FirstDupCheck tid h s → KernelData.UserExecution s.external tid →
      s.RIP = 0x40446c → FirstDupCheck tid (h ++ [⟨s,.run i,u,es⟩]) u
  | current {h s u picked es} : FirstDupCheck tid h s → s.external.current = some picked →
      FirstDupCheck tid (h ++ [⟨s,.schedule picked,u,es⟩]) u
  | network {h s u id event es} : FirstDupCheck tid h s →
      FirstDupCheck tid (h ++ [⟨s,.network id event,u,es⟩]) u

private theorem FirstDupCheck.state_status {h s w tid} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ ReadyToStepAt 0 true s ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479d0 ∧
      (s.RIP = 0x40446c ∨ s.RIP = 0x40446f) ∧ s.regValue .rbx = 0x44e040 ∧ ForkStatusWord h s tid ∧ ChildSignalClear s tid := by
  induction span generalizing w with
  | @ret h s u i es before ref =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,ready,setup,sp,pc,base,word,_⟩ := before.ret_status other src
      (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])) ref (last_segment inv.reached).1
    exact ⟨mem,ReadyToStepAt.of_inputs ready,setup,sp,.inl pc,base,word,before.clear_after_ret other src
      (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])) ref (last_segment inv.reached).1⟩
  | @test h s u i es before ref pc ih =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,rdy,setup,sp,_,base,word,quiet⟩ := ih src
      (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have image := (mem ref.task (TaskAt.lookup ref.toTaskAt)).1
    have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs rdy
    have step : Engine.step P s (.run i) = .next u es := (last_segment inv.reached).1
    obtain ⟨next,run,prepared,held,frame⟩ := census_run DupCall.input.testResult ref (user_execution_lookup ref)
      image i ready pc pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have same : u.external = s.external := frame
    have preserved : stackPtr u = stackPtr s := held.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [.flags,.rip]; decide) rfl
    exact ⟨by simpa only [ForkMemory,same] using mem,ReadyToStepAt.of_inputs prepared,
      (setup_census ref (VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image)
        ready setup run DupCall.input.testResult pc pc).1,preserved.trans sp,.inr held.rip,
      (show u.regValue .rbx = s.regValue .rbx from held.agrees.agree (.reg 3) (by change Component.reg 3 ∉ [.flags,.rip]; decide) rfl).trans base,
      word.step (StatusReads.same same),quiet.of_tasks (congrArg KernelData.tasks same)⟩
  | @current h s u picked es before on ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,ready,setup,stack,pos,base,word,quiet⟩ := ih src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have same : u = s := (Procs.schedule_current_identity on (last_segment inv.reached).1).1
    refine ⟨same ▸ mem,same ▸ ready,same ▸ setup,same ▸ stack,same ▸ pos,same ▸ base,?_,same ▸ quiet⟩
    exact word.schedule (prior (pre := h) (e := e) (tail := []) rfl).1 (last_segment inv.reached).1
  | @network h s u id event es before ih =>
    let e : Edge := ⟨s,.network id event,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,ready,setup,sp,pc,base,word,quiet⟩ := ih src
      (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.network id event) = .next u es := (last_segment inv.reached).1
    have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external})
      (EngineProjection.network_view step)
    change u = {s with external := u.external} at cpu
    exact ⟨mem.network step,cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ ready,
      cpu ▸ setup.external _,by rw [cpu]; exact sp,by rw [cpu]; exact pc,by rw [cpu]; exact base,word.network step,quiet.of_tasks (network_child_tables step).1⟩

theorem FirstDupCheck.state {h s w tid} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ ReadyToStepAt 0 true s ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479d0 ∧
      (s.RIP = 0x40446c ∨ s.RIP = 0x40446f) := by
  obtain ⟨mem,ready,setup,sp,pc,_⟩ := span.state_status other inv prior
  exact ⟨mem,ready,setup,sp,pc⟩

/-- The conditional jump after any dup2 result only changes RIP.
Both destinations retain the processor controls and the child's own memory. -/
theorem dup_sign_frame (site : DupCall) {s : KernelState} {tid}
    (ref : KernelData.UserExecution s.external tid) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (pc : s.RIP = site.signPc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      (u.RIP = 0x405db1 ∨ u.RIP = site.signPc + (6 : BitVec 64)) ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ VM.SyscallSetup u ∧
      stackPtr u = stackPtr s ∧ u.regValue .rbx = s.regValue .rbx := by
  let disp := ((0x405db1 : BitVec 64) - (site.signPc + (6 : BitVec 64))).setWidth 32
  have text : ∀ x ∈ X86.UserProcess.codeRange site.signPc (0x0f :: jccOpcode32 8 :: immBytes 32 disp), x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (site.signPc.toNat - 0x400000) 6
    all_goals cases site <;> decide +kernel
  have target : branchTarget site.signPc 6 (disp.signExtend 64) = 0x405db1 := by cases site <;> decide +kernel
  have free : refusalFree (0x0f :: jccOpcode32 8 :: immBytes 32 disp) = true := by cases site <;> decide +kernel
  obtain ⟨u,run,rip,same,next,keep⟩ := branch_to_reporter ref (user_execution_lookup ref) image i ready site.signPc 8 disp pc target text free
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  refine ⟨u,run,?_,same,next,(setup_jcc ref code ready setup run pc 8 disp text free (by rw [target]; decide)).1,keep 4,keep 3⟩
  split at rip <;> first | exact .inl rip | exact .inr rip

private theorem FirstDupCheck.sign_clear {h s w tid i u es} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x40446f) (step : Engine.step P s (.run i) = .next u es) :
    ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧ stackPtr u = 0x4479d0 ∧
      (u.RIP = 0x405db1 ∨ u.RIP = 0x404475) ∧ u.regValue .rbx = 0x44e040 ∧
      ForkStatusWord (h ++ [⟨s,.run i,u,es⟩]) u tid ∧ ChildSignalClear u tid := by
  obtain ⟨mem,rdy,setup,sp,_,bx,word,quiet⟩ := span.state_status other inv prior
  obtain ⟨v,run,ip,same,next,control,stack,base⟩ := dup_sign_frame .input ref
    (mem ref.task (TaskAt.lookup ref.toTaskAt)).1 i (ReadyToStepAt.of_inputs rdy) setup pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  exact ⟨by simpa only [ForkMemory,same] using mem,ReadyToStepAt.of_inputs next,control,stack.trans sp,ip,
    base.trans bx,word.step (StatusReads.same same),quiet.of_tasks (congrArg KernelData.tasks same)⟩

theorem FirstDupCheck.sign {h s w tid i u es} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x40446f) (step : Engine.step P s (.run i) = .next u es) :
    ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧ stackPtr u = 0x4479d0 ∧
      (u.RIP = 0x405db1 ∨ u.RIP = 0x404475) ∧ u.regValue .rbx = 0x44e040 ∧
      ForkStatusWord (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  obtain ⟨mem,ready,setup,sp,pc,bx,word,_⟩ := span.sign_clear other inv prior ref pc step
  exact ⟨mem,ready,setup,sp,pc,bx,word⟩

theorem FirstDupCheck.clear_after_sign {h s w tid i u es} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x40446f) (step : Engine.step P s (.run i) = .next u es) : ChildSignalClear u tid :=
  (span.sign_clear other inv prior ref pc step).2.2.2.2.2.2.2

/-- Both signed outcomes have an accepted jump. The failure branch reaches
the measured reporter address even before its first descriptor load. -/
theorem FirstDupCheck.progress {h s w tid} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid)
    (i : StepInputs) : ∃ u, Engine.step P s (.run i) = .next u [] := by
  obtain ⟨mem,rdy,control,_,test | sign⟩ := span.state other inv prior
  · obtain ⟨u,ran,_⟩ := census_run DupCall.input.testResult ref (user_execution_lookup ref)
      (mem ref.task (TaskAt.lookup ref.toTaskAt)).1 i (ReadyToStepAt.of_inputs rdy) test test
    exact ⟨u,ran⟩
  · obtain ⟨u,run,_⟩ := dup_sign_frame .input ref (mem ref.task (TaskAt.lookup ref.toTaskAt)).1 i
      (ReadyToStepAt.of_inputs rdy) control sign
    exact ⟨u,run⟩

/-- Both outcomes of the input dup2 preserve this incarnation. The negative
branch carries its saved status descriptor into the reporter's first load. -/
theorem FirstDupCheck.run_next {h s w tid} (span : FirstDupCheck tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4) (i : StepInputs) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ RecordedPhase (h ++ [⟨s,.run i,u,[]⟩]) u tid ph := by
  obtain ⟨mem,rdy,_,_,pos,base,word,_⟩ := span.state_status other inv prior
  have within : s.RIP.toNat ∈ ([0x40446c,0x40446f] : List Nat) := by rcases pos with e | e <;> rw [e] <;> decide
  have rows : ∀ n ∈ ([0x40446c,0x40446f] : List Nat), ∃ row ∈ armRows, row.1 = n := by decide +kernel
  have atArm := rows _ within
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate atArm
  have apart (addr : BitVec 64) (outside : addr.toNat ∉ ([0x40446c,0x40446f] : List Nat)) (eq : s.RIP = addr) : False :=
    outside (eq ▸ within)
  obtain ⟨u,next,run,change,held,_⟩ := fork_dup_run walk.last ref (user_execution_lookup ref)
    (mem ref.task (TaskAt.lookup ref.toTaskAt)).1 i (ReadyToStepAt.of_inputs rdy)
    (fun eq => (apart _ (by decide) eq).elim) (fun eq => (apart _ (by decide) eq).elim)
    (fun k eq => (apart _ (by cases k <;> decide) eq).elim)
    (fun _ _ _ => ⟨congrArg BitVec.toNat base,word cut birth live⟩) atArm
  let e : Edge := ⟨s,.run i,u,[]⟩
  have record : RecordedPhase h s tid (.setup j) := ⟨pre,f,tail,p,cut,birth,live,walk⟩
  have index : outstandingChild (h ++ [e]) = some tid := (outstandingChild_snoc h e).trans record.index
  refine ⟨u,next,run,pre,f,tail ++ [e],p,by simp [cut,e],birth,?_,walk.step run change held⟩
  intro n bound
  by_cases early : n ≤ tail.length
  · simpa only [List.take_append_of_le_length early] using live n early
  · have whole : n = (tail ++ [e]).length := by simp at bound ⊢; omega
    rw [whole,List.take_length]
    simpa [cut] using index

end ProvableZdr.Gate.Proof.Extra.ChildTrack
