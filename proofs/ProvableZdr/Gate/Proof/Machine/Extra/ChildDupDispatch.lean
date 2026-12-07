import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupEntry

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86Proofs Census X86 X86.Helpers X86.UserProcess

/-- Arithmetic and register moves in the three dup2 dispatchers and their shared wrapper. -/
inductive DupLinear
  | mark (k : DupCall) | compare (k : DupCall) | target (k : DupCall)
  | stdoutSource | stderrSource | testResult (k : DupCall) | wrapper (op : DupInstruction)

noncomputable def DupLinear.row : DupLinear → FastEffectSite
  | .mark k => k.mark | .compare k => k.compare | .target k => k.setTarget
  | .stdoutSource => F4011a0P13.row404487 | .stderrSource => F4011a0P13.row4044aa
  | .testResult k => k.testResult | .wrapper op => op.row

noncomputable def DupLinear.next : DupLinear → BitVec 64
  | .mark k => k.compare.pc | .compare k => k.jump | .target k => k.afterTarget
  | .stdoutSource => DupCall.stdout.pc | .stderrSource => DupCall.stderr.pc
  | .testResult k => k.signPc | .wrapper op => op.next

private def dupStackAt (pc : Nat) : BitVec 64 :=
  if 0x400180 ≤ pc ∧ pc ≤ 0x400192 then 0x4479c8 else 0x4479d0

private structure DupDispatchState (h : List Edge) (s : KernelState) (tid : Tid) : Prop where
  memory : ForkMemory s tid
  ready : ReadyToStepAt 0 true s
  setup : VM.SyscallSetup s
  stack : stackPtr s = dupStackAt s.RIP.toNat
  pos : s.RIP.toNat ∈ forkDestinations
  number : s.RIP = 0x400190 → (s.regValue .rax).toNat = 33
  base : s.regValue .rbx = 0x44e040
  word : ForkStatusWord h s tid
  clear : ChildSignalClear s tid

private theorem DupDispatchState.linear {h s u tid i es} (src : DupDispatchState h s tid)
    (op : DupLinear) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = op.row.pc)
    (step : Engine.step P s (.run i) = .next u es) : DupDispatchState (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  have image := (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs src.ready
  have guard : op.row.pre (attemptState s i.bits) := by
    cases op <;> first | assumption | (rename_i k; cases k <;> exact pc)
  obtain ⟨v,run,next,hold,ext⟩ := census_run op.row ref (user_execution_lookup ref) image i ready pc guard
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have rip : u.RIP = op.next := by
    cases op <;> first | exact hold.rip | (rename_i k; cases k <;> exact hold.rip)
  have same : u.external = s.external := by
    cases op <;> first | exact ext | (rename_i k; cases k <;> exact ext)
  have preserved (idx : BitVec 5) (use : idx = 3 ∨ idx = 4) : u.GPR[gprIndex idx] = s.GPR[gprIndex idx] := by
    apply hold.agrees.agree (.reg idx) _ rfl
    rcases use with rfl | rfl <;> cases op <;> first | exact of_decide_eq_true rfl | (rename_i k; cases k <;> exact of_decide_eq_true rfl)
  have slot : dupStackAt op.row.pc.toNat = dupStackAt op.next.toNat := by
    cases op <;> first | rfl | (rename_i k; cases k <;> rfl)
  refine ⟨by simpa only [ForkMemory,same] using src.memory,ReadyToStepAt.of_inputs next,
    (setup_census ref code ready src.setup run _ pc guard).1,?_,?_,?_,(preserved 3 (.inl rfl)).trans src.base,
    src.word.step (StatusReads.same same),src.clear.of_tasks (congrArg KernelData.tasks same)⟩
  · rw [rip]
    exact (preserved 4 (.inr rfl)).trans (src.stack.trans (pc ▸ slot))
  · rw [rip]
    cases op <;> first | decide +kernel | (rename_i k; cases k <;> decide +kernel)
  · rw [rip]
    intro issue
    have only : ∀ q : DupLinear, q.next = 0x400190 → q = .wrapper .number := by
      intro q eq; cases q <;> first | exact (absurd eq (by decide +kernel)) | (rename_i k; cases k <;> first | rfl | exact (absurd eq (by decide +kernel)))
    cases only op issue
    exact congrArg BitVec.toNat (show u.regValue .rax = 33 from hold.writes)

private theorem DupDispatchState.compareJump {h s u tid i es} (src : DupDispatchState h s tid)
    (k : DupCall) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = k.jump)
    (step : Engine.step P s (.run i) = .next u es) : DupDispatchState (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  let disp := ((0x405db1 : BitVec 64) - (k.jump + (6 : BitVec 64))).setWidth 32
  have text : ∀ x ∈ codeRange k.jump (0x0f :: jccOpcode32 4 :: immBytes 32 disp), x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (k.jump.toNat - 0x400000) 6
    all_goals cases k <;> decide +kernel
  have dest : branchTarget k.jump 6 (disp.signExtend 64) = 0x405db1 := by cases k <;> decide +kernel
  have free : refusalFree (0x0f :: jccOpcode32 4 :: immBytes 32 disp) = true := by cases k <;> decide +kernel
  have image := (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs src.ready
  obtain ⟨v,run,rip,same,next,keep⟩ := branch_to_reporter ref (user_execution_lookup ref) image i ready k.jump 4 disp pc dest text free
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have stack : stackPtr s = 0x4479d0 := src.stack.trans (by rw [pc]; cases k <;> rfl)
  refine ⟨by simpa only [ForkMemory,same] using src.memory,ReadyToStepAt.of_inputs next,
    (setup_jcc ref code ready src.setup run pc 4 disp text free (by rw [dest]; decide)).1,?_,?_,?_,
    (keep 3).trans src.base,src.word.step (StatusReads.same same),src.clear.of_tasks (congrArg KernelData.tasks same)⟩
  · rw [rip]; split <;> cases k <;> exact (keep 4).trans stack
  · rw [rip]; split <;> cases k <;> decide +kernel
  · rw [rip]; split <;> cases k <;> exact nofun

private theorem DupDispatchState.sign {h s u tid i es} (src : DupDispatchState h s tid)
    (k : DupCall) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = k.signPc)
    (step : Engine.step P s (.run i) = .next u es) : DupDispatchState (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  obtain ⟨v,run,pos,same,ready,control,stack,base⟩ := dup_sign_frame k ref
    (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1 i (ReadyToStepAt.of_inputs src.ready) src.setup pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have sp : stackPtr s = 0x4479d0 := src.stack.trans (by rw [pc]; cases k <;> rfl)
  refine ⟨by simpa only [ForkMemory,same] using src.memory,ReadyToStepAt.of_inputs ready,control,
    ?_,?_,?_,base.trans src.base,src.word.step (StatusReads.same same),src.clear.of_tasks (congrArg KernelData.tasks same)⟩
  · rcases pos with hit | hit <;> rw [hit] <;> cases k <;> exact stack.trans sp
  · rcases pos with hit | hit <;> rw [hit] <;> cases k <;> decide +kernel
  · rcases pos with hit | hit <;> rw [hit] <;> cases k <;> exact nofun

private theorem DupDispatchState.call {h s u tid i es p j} (src : DupDispatchState h s tid)
    (held : Holds rules tid p (.setup j) s) (k : DupCall) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = k.pc) (step : Engine.step P s (.run i) = .next u es) :
    DupDispatchState (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs src.ready
  have stack : stackPtr s = 0x4479d0 := src.stack.trans (by rw [pc]; cases k <;> rfl)
  obtain ⟨v,run,ip,sp,mem,next,_⟩ := src.memory.dup_call k held ref i ready pc stack
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have image := (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  obtain ⟨base,reads⟩ := dupCall_status k src.memory ref ready pc stack run
  exact ⟨mem,ReadyToStepAt.of_inputs next,(setup_call ref code ready src.setup run k pc stack src.memory).1,
    by rw [ip]; exact sp,by rw [ip]; decide +kernel,by rw [ip]; exact nofun,
    base.trans src.base,src.word.step reads,src.clear.of_tasks (setup_call ref code ready src.setup run k pc stack src.memory).2.2⟩

private theorem DupDispatchState.ret {h s u tid i es p j} (src : DupDispatchState h s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x400192) (step : Engine.step P s (.run i) = .next u es) :
    DupDispatchState (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  obtain ⟨k,small,regs⟩ := dup_ret_registers held ref pc
  let dest := BitVec.ofNat 64 (dup2Ret k)
  have val : dest.toNat = dup2Ret k := by unfold dest dup2Ret; split <;> first | rfl | (split <;> rfl)
  have low : dest.toNat < LinuxUserProofs.Memory.userLimit := by rw [val]; unfold dup2Ret; split <;> first | decide | (split <;> decide)
  obtain ⟨read,value⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) dest (by decide) ref.selected
    (by rw [val]; exact regs.2.2.2.2.2.2.2.2.1 _ rfl)
  have image := (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have text : ∀ x ∈ codeRange 0x400192 [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x192 1
    all_goals decide +kernel
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs src.ready
  obtain ⟨v,run,ip,same,next,sp,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref) ready pc
    (fun x hx => code x (text x hx)) (by decide) read value low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have loc := (congrArg BitVec.toNat ip).trans val
  have slot : stackPtr s = 0x4479c8 := src.stack.trans (by rw [pc]; rfl)
  refine ⟨by simpa only [ForkMemory,same] using src.memory,ReadyToStepAt.of_inputs next,
    (setup_ret ref code ready src.setup run pc text read value low).1,?_,?_,?_,(keep 3 (by decide)).trans src.base,
    src.word.step (StatusReads.same same),src.clear.of_tasks (congrArg KernelData.tasks same)⟩
  · rw [sp,slot,loc]; unfold dup2Ret; split <;> first | rfl | (split <;> rfl)
  · rw [loc]; unfold dup2Ret; split <;> first | decide +kernel | (split <;> decide +kernel)
  · have off : dup2Ret k ≠ 0x400190 := by unfold dup2Ret; split <;> first | decide | (split <;> decide)
    intro sys
    rw [sys] at loc
    exact (off loc.symm).elim

private theorem DupDispatchState.issue {h s u tid i es} (src : DupDispatchState h s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = 0x400190)
    (step : Engine.step P s (.run i) = .next u es) : FirstDupPending u tid ∧ ForkStatusWord (h ++ [⟨s,.run i,u,es⟩]) u tid := by
  have rax : ((Machine.ThreadContext.capture s).get .rax).toNat = 33 := src.number pc
  have num : (Engine.syscallNumber (Machine.ThreadContext.capture s)).toNat = 33 := by simp [Engine.syscallNumber,BitVec.toNat_setWidth,rax]
  have bytes := (wrapper_code .dup2 ref (src.memory ref.task (TaskAt.lookup ref.toTaskAt)).1 (congrArg BitVec.toNat pc)).1
  obtain ⟨pending,reads⟩ := pending_dup_of_issue ref src.memory (ReadyToStepAt.of_inputs src.ready) src.setup pc num
    (src.stack.trans (by rw [pc]; rfl)) src.base (src.clear _ (TaskAt.lookup ref.toTaskAt)) bytes step
  exact ⟨pending,src.word.step reads⟩

private theorem dupDispatch_reply {h s u tid w answers es} (pending : FirstDupPending s tid)
    (word : ForkStatusWord h s tid) (other : tid ≠ pid1) (inv : Invariant installed h s w)
    (prior : ForkSources h) (mi : MachineInv s) (old : ChildTrack rules h s)
    (step : Engine.step P s (.reply answers) = .next u es) : DupDispatchState (h ++ [⟨s,.reply answers,u,es⟩]) u tid := by
  obtain ⟨call,lookup,nr,_⟩ := pending.2.2
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact (by decide : 33 ∉ Llama2c.allowedNumbers) allowed
  obtain ⟨pre,f,tail,p,ph,cut,birth,_,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (Option.get_mem call.present)
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 33) nr (by decide) (by decide) gate
  obtain ⟨v,prev⟩ := inv.prefix pre.length f (by simp [cut])
  have atBirth : Invariant installed pre f.before v := by simpa [cut] using prev
  have bound := birth.statusFd_bounds atBirth (prior cut).1 (last_segment (cut ▸ inv.reached)).1
  obtain ⟨_,_,_,_,mem,ready,control,stack,ip,clear,base,reads⟩ := pending.reply mi walk.last bound.1 step
  exact ⟨mem,ready,control,by rw [ip]; exact stack,by rw [ip]; decide +kernel,
    fun eq => by rw [eq] at ip; contradiction,base,word.step reads,clear⟩

/-- Physical execution between consecutive dup2 replies, including the next
wrapper's CALL and the shared syscall entry. The two error branches may enter the reporter. -/
inductive DupExecution (tid : Tid) : Bool → List Edge → KernelState → Prop where
  | start {h s} : AfterInputDup tid h s → DupExecution tid false h s
  | linear {h s u i es} : DupExecution tid false h s → (op : DupLinear) → KernelData.UserExecution s.external tid →
      s.RIP = op.row.pc → DupExecution tid false (h ++ [⟨s,.run i,u,es⟩]) u
  | compareJump {h s u i es} : DupExecution tid false h s → (k : DupCall) → KernelData.UserExecution s.external tid →
      s.RIP = k.jump → DupExecution tid false (h ++ [⟨s,.run i,u,es⟩]) u
  | sign {h s u i es} : DupExecution tid false h s → (k : DupCall) → KernelData.UserExecution s.external tid →
      s.RIP = k.signPc → DupExecution tid false (h ++ [⟨s,.run i,u,es⟩]) u
  | call {h s u i es} : DupExecution tid false h s → (k : DupCall) → KernelData.UserExecution s.external tid →
      childExecutable s tid ≠ some 4 → s.RIP = k.pc → DupExecution tid false (h ++ [⟨s,.run i,u,es⟩]) u
  | current {h s u picked es} : DupExecution tid false h s → s.external.current = some picked →
      DupExecution tid false (h ++ [⟨s,.schedule picked,u,es⟩]) u
  | network {h s u id event es} : DupExecution tid false h s → DupExecution tid false (h ++ [⟨s,.network id event,u,es⟩]) u

  | ret {h s u i es} : DupExecution tid false h s → KernelData.UserExecution s.external tid →
      childExecutable s tid ≠ some 4 → s.RIP = 0x400192 → DupExecution tid false (h ++ [⟨s,.run i,u,es⟩]) u
  | issue {h s u i es} : DupExecution tid false h s → KernelData.UserExecution s.external tid →
      s.RIP = 0x400190 → DupExecution tid true (h ++ [⟨s,.run i,u,es⟩]) u
  | pending {h s u d es} : DupExecution tid true h s → (∀ a, d ≠ .reply a) →
      DupExecution tid true (h ++ [⟨s,d,u,es⟩]) u
  | reply {h s u answers es} : DupExecution tid true h s → DupExecution tid false (h ++ [⟨s,.reply answers,u,es⟩]) u

abbrev DupDispatch (tid : Tid) := DupExecution tid false

private theorem forkSource_snoc {h e w} (inv : Invariant installed (h ++ [e]) e.after w)
    (prior : ForkSources (h ++ [e])) :
    ∃ v, Invariant installed h e.before v ∧ ForkSources h := by
  obtain ⟨v,prev⟩ := inv.prefix h.length e (by simp)
  exact ⟨v,by simpa using prev,fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [cut])⟩

private def DupResources (tid : Tid) (h : List Edge) (s : KernelState) : Bool → Prop
  | false => DupDispatchState h s tid
  | true => FirstDupPending s tid ∧ ForkStatusWord h s tid

private theorem DupExecution.state {h s w tid issued} (span : DupExecution tid issued h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : DupResources tid h s issued := by
  induction span generalizing w with
  | start before =>
    obtain ⟨mem,ready,setup,stack,pos,base,word⟩ := before.state other inv prior
    refine ⟨mem,ready,setup,?_,?_,?_,base,word,before.clear other inv prior⟩
    · rcases pos with hit | hit <;> rw [hit] <;> exact stack
    · rcases pos with hit | hit <;> rw [hit] <;> decide +kernel
    · rcases pos with hit | hit <;> rw [hit] <;> exact nofun
  | linear _ op ref pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    exact DupDispatchState.linear (ih src past) op ref pc (last_segment inv.reached).1
  | compareJump _ k ref pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    exact DupDispatchState.compareJump (ih src past) k ref pc (last_segment inv.reached).1
  | sign _ k ref pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    exact DupDispatchState.sign (ih src past) k ref pc (last_segment inv.reached).1
  | @call h s u i es _ k ref gate pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    have track := (prior (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl).2.2.2.1
    obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation track src.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
    have addr : ∃ row ∈ armRows, row.1 = s.RIP.toNat := by rw [pc]; cases k <;> decide +kernel
    obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
      ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate addr
    exact DupDispatchState.call (ih src past) walk.last k ref pc (last_segment inv.reached).1
  | @current h s u picked es _ on ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    obtain ⟨mem,ready,setup,sp,pos,num,bx,word,clear⟩ := ih src past
    have step : Engine.step P s (.schedule picked) = .next u es := (last_segment inv.reached).1
    have same := (Procs.schedule_current_identity on step).1
    exact ⟨same ▸ mem,same ▸ ready,same ▸ setup,same ▸ sp,same ▸ pos,same ▸ num,same ▸ bx,
      word.schedule (prior (pre := h) (e := ⟨s,.schedule picked,u,es⟩) (tail := []) rfl).1 step,same ▸ clear⟩
  | @network h s u id event es _ ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    obtain ⟨mem,ready,setup,sp,pos,num,bx,word,clear⟩ := ih src past
    have step : Engine.step P s (.network id event) = .next u es := (last_segment inv.reached).1
    have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external}) (EngineProjection.network_view step)
    change u = {s with external := u.external} at cpu
    exact ⟨mem.network step,cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ ready,
      cpu ▸ setup.external _,by rw [cpu]; exact sp,by rw [cpu]; exact pos,by rw [cpu]; exact num,by rw [cpu]; exact bx,word.network step,clear.of_tasks (network_child_tables step).1⟩

  | @ret h s u i es _ ref gate pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    have track := (prior (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl).2.2.2.1
    obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation track src.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
    have addr : ∃ row ∈ armRows, row.1 = s.RIP.toNat := by rw [pc]; decide +kernel
    obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
      ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate addr
    exact DupDispatchState.ret (ih src past) walk.last ref pc (last_segment inv.reached).1
  | issue _ ref pc ih =>
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    exact DupDispatchState.issue (ih src past) ref pc (last_segment inv.reached).1
  | @pending h s u d es _ notReply ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    obtain ⟨pending,word⟩ := ih src past
    obtain ⟨next,reads⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkPending
      ProvableZdr.Gate.Proof.Extra.ChildTrack.FirstDupPending.nonreply_reads) pending
      (prior (pre := h) (e := e) (tail := []) rfl).1 notReply (last_segment inv.reached).1
    exact ⟨next,word.step reads⟩
  | @reply h s u answers es _ ih =>
    let e : Edge := ⟨s,.reply answers,u,es⟩
    obtain ⟨_,src,past⟩ := forkSource_snoc inv prior
    obtain ⟨pending,word⟩ := ih src past
    obtain ⟨mi,_,_,track,_⟩ := prior (pre := h) (e := e) (tail := []) rfl
    exact dupDispatch_reply pending word other src past mi track (last_segment inv.reached).1

theorem DupDispatch.operands {h s w tid} (span : DupDispatch tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (i : StepInputs) :
    VM.CodeInSpace Img.image s.external ref.task.space ∧ ReadyToStepAt i.tsc i.pageFaultPresent s ∧ RunOperandsAt h s tid := by
  have state : DupDispatchState h s tid := span.state other inv prior
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  exact ⟨(state.memory ref.task (TaskAt.lookup ref.toTaskAt)).1,ReadyToStepAt.of_inputs state.ready,pre,f,tail,p,ph,cut,birth,live,walk,
    dupEntry_operands ref state.memory state.setup state.pos state.number
      (fun k pc => state.stack.trans (by rw [pc]; cases k <;> rfl)) (fun pc => state.stack.trans (by rw [pc]; rfl))
      state.base (state.word cut birth live)⟩

/-- The first reporter load after any failed dup2 reads the saved status
word. The physical stack and the decoded image survive the load. -/
theorem DupDispatch.reporter_load {h s u w tid i es} (span : DupDispatch tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (pc : s.RIP = 0x405db1) (step : Engine.step P s (.run i) = .next u es) :
    ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧ stackPtr u = 0x4479d0 ∧
      u.RIP = 0x405db8 ∧ ∃ ph, SavedAt (h ++ [⟨s,.run i,u,es⟩]) u tid ph := by
  have st : DupDispatchState h s tid := span.state other inv prior
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  obtain ⟨v,prev⟩ := inv.prefix pre.length f (by simp [cut])
  have before : Invariant installed pre f.before v := by simpa [cut] using prev
  have small := (birth.statusFd_bounds before (prior cut).1 (last_segment (cut ▸ inv.reached)).1).2
  let fd := BitVec.ofNat 32 p.statusFd
  have enc : fd.toNat = p.statusFd := Nat.mod_eq_of_lt (by omega)
  have bytes : taskBytes s tid 0x451094 (leBytes 4 fd.toNat) := by rw [enc]; exact st.word cut birth live
  have image := (st.memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs st.ready
  obtain ⟨v,run,ip,same,next,_,keep⟩ := descriptor_load_step .status ref (user_execution_lookup ref) image i ready pc st.base fd bytes
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have machines : ∀ e ∈ h, MachineInv e.before := by
    intro e member; obtain ⟨pre,tail,cut⟩ := List.append_of_mem member; exact (prior cut).1
  obtain ⟨_,_,operands⟩ := span.operands other inv prior old ref i
  obtain ⟨v,ph,accepted,saved⟩ := prepared_run_saved inv machines ref (user_execution_lookup ref) gate image ready operands
  cases (Step.Result.next.inj (run.symm.trans accepted)).1
  exact ⟨by simpa only [ForkMemory,same] using st.memory,ReadyToStepAt.of_inputs next,
    (setup_descriptor ref code ready st.setup run .status pc st.base fd bytes).1,
    (keep 4 (by decide)).trans (st.stack.trans (by rw [pc]; rfl)),ip,ph,saved⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
