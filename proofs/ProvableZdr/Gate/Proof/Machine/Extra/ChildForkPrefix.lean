import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkStatus
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86Proofs Census X86 X86.Helpers X86.UserProcess

private abbrev headPcs : List Nat :=
  [0x400216,0x4037aa,0x4037ad,0x4037b3,0x404444,0x40444b,0x404452,0x404455,0x404458,0x40445e,0x404465,0x404467,0x400180,0x400182,0x400185,0x400188,0x40018b]

private def headStack (ip : Nat) : BitVec 64 :=
  if ip = 0x400216 ∨ (0x400180 ≤ ip ∧ ip ≤ 0x400190) then 0x4479c8 else 0x4479d0

private def AtDupNumber (s : KernelState) : Prop :=
  s.RIP = 0x400190 → (s.regValue .rax).toNat = 33

/-- The child runs from its fork return through the first dup2 wrapper. Network events
and repeated selections of the current task may occur between any two instructions. -/
inductive ForkHead (tid : Tid) : List Edge → KernelState → Prop where
  | start {h s} : FirstForkSwitch h s tid → ForkHead tid h s
  | current {h s u picked es} : ForkHead tid h s → s.external.current = some picked →
      ForkHead tid (h ++ [⟨s,.schedule picked,u,es⟩]) u
  | network {h s u id event es} : ForkHead tid h s →
      ForkHead tid (h ++ [⟨s,.network id event,u,es⟩]) u
  | run {h s u i es} : ForkHead tid h s → (ref : KernelData.UserExecution s.external tid) →
      childExecutable s tid ≠ some 4 → s.RIP.toNat ∈ headPcs →
      ForkHead tid (h ++ [⟨s,.run i,u,es⟩]) u

private def HeadState (tid : Tid) (s : KernelState) (i : StepInputs) : Prop :=
  ForkMemory s tid ∧ ReadyToStepAt i.tsc i.pageFaultPresent s ∧
    s.RIP.toNat ∈ 0x400190 :: headPcs ∧ stackPtr s = headStack s.RIP.toNat ∧ VM.SyscallSetup s ∧ AtDupNumber s

private theorem head_result {s u : KernelState} {tid p j i es}
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (mem : ForkMemory s tid) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (stack : stackPtr s = headStack s.RIP.toNat) (setup : VM.SyscallSetup s)
    (pc : s.RIP.toNat ∈ headPcs) (edge : Engine.step P s (.run i) = .next u es) :
    HeadState tid u i ∧ Bridge.Ordinary tid s i u ∧ u.external.tasks = s.external.tasks ∧
      u.regValue .rbx = s.regValue .rbx ∧ StatusReads tid s u := by
  have user := user_execution_lookup ref
  have image := (mem ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have finish {v : KernelState} (run : Engine.step P s (.run i) = .next v [])
      (memory : ForkMemory v tid) (next : ReadyToStepAt i.tsc i.pageFaultPresent v) {addr : BitVec 64}
      (rip : v.RIP = addr) (loc : addr.toNat ∈ 0x400190 :: headPcs) (sp : stackPtr v = headStack addr.toNat)
      (base : v.regValue .rbx = s.regValue .rbx) (reads : StatusReads tid s v)
      (control : OrdinarySetup tid s i u) (number : addr = 0x400190 → (v.regValue .rax).toNat = 33) :
      HeadState tid u i ∧ Bridge.Ordinary tid s i u ∧ u.external.tasks = s.external.tasks ∧
      u.regValue .rbx = s.regValue .rbx ∧ StatusReads tid s u := by
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (edge.symm.trans run)
    exact ⟨⟨memory,next,rip ▸ loc,rip ▸ sp,control.1,fun atIssue => number (rip.symm.trans atIssue)⟩,control.2.1,control.2.2,base,reads⟩
  have read {v : KernelState} (same : v.external = s.external) : ForkMemory v tid := by
    simpa only [ForkMemory,same] using mem
  have simple (row : FastEffectSite) (here : s.RIP = row.pc) (dst : BitVec 64)
      (pre : row.pre (attemptState s i.bits)) (rip : (row.effect (attemptState s i.bits)).rip = dst)
      (same : (applyWrites s (row.effect (attemptState s i.bits)).writes).external = s.external)
      (rbx : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
      (rsp : effectKeepsRsp (row.effect (attemptState s i.bits)) = true)
      (frame : headStack row.pc.toNat = headStack dst.toNat) (loc : dst.toNat ∈ 0x400190 :: headPcs)
      (number : dst = 0x400190 → ∀ v, (row.effect (attemptState s i.bits)).Holds s v → (v.regValue .rax).toNat = 33) :
      HeadState tid u i ∧ Bridge.Ordinary tid s i u ∧ u.external.tasks = s.external.tasks ∧
      u.regValue .rbx = s.regValue .rbx ∧ StatusReads tid s u := by
    obtain ⟨v,run,next,holds,ext⟩ := census_run row ref user image i ready here pre
    have sp : stackPtr v = stackPtr s := holds.agrees.agree (.reg 4) (not_mem_components_rsp_of_keeps rsp) rfl
    exact finish run (read (ext.trans same)) next (holds.rip.trans rip) loc (sp.trans (stack.trans (here ▸ frame)))
      (holds.agrees.agree (.reg 3) rbx rfl) (StatusReads.same (ext.trans same))
      (setup_census ref code ready setup edge row here pre) (fun hit => number hit v holds)
  simp only [headPcs,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with ret | test | sign | zero | flag | loadIn | mark | compare | jump | loadOut | target | call | rdx | r10 | r8 | r9 | setNumber
  · have row := arm_source (k := 0) (regs := {rax0 := true,base := true,ret := some 0x4037aa})
      held ref ret (by decide +kernel) (by decide +kernel)
    obtain ⟨readable,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) (0x4037aa : BitVec 64)
      (by decide) ref.selected (row.2.2.2.2.2.2.2.2.1 _ rfl)
    have text : ∀ x ∈ codeRange 0x400216 [0xc3], x ∈ Img.code := by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x216 1
      all_goals decide +kernel
    obtain ⟨_,run,rip,same,next,sp,keep⟩ := gate_ret_frame (addr := 0x400216) ref i user ready (BitVec.toNat_inj.mp ret)
      (fun x hx => code x (text x hx)) (by decide) readable saved (by decide)
    exact finish run (read same) next rip (by decide) (by rw [sp,stack,ret]; decide)
      (keep 3 (by decide)) (StatusReads.same same)
      (setup_ret ref code ready setup edge (show s.RIP = 0x400216 from BitVec.toNat_inj.mp ret) text readable saved (by decide)) nofun
  · exact simple F4011a0P09.row4037aa (BitVec.toNat_inj.mp test) 0x4037ad (BitVec.toNat_inj.mp test) rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · have row := arm_source (k := 0) (regs := ForkBranch.sign.source.2) held ref sign (by decide +kernel) (by decide +kernel)
    obtain ⟨_,run,rip,same,next,_,keep⟩ := fork_sign_frame ref user code (BitVec.toNat_inj.mp sign) (row.2.2.1 _ rfl) i ready
    exact finish run (read same) next rip (by decide) ((keep 4).trans (stack.trans (by rw [sign]; rfl)))
      (keep 3) (StatusReads.same same)
      (setup_jcc ref code ready setup edge (show s.RIP = 0x4037ad from BitVec.toNat_inj.mp sign) 8 0x2ae (by
        apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x37ad 6
        all_goals decide +kernel) (by decide +kernel) (by decide)) nofun
  · have row := arm_source (k := 0) (regs := ForkBranch.zero.source.2) held ref zero (by decide +kernel) (by decide +kernel)
    obtain ⟨_,run,rip,same,next,keep⟩ := fork_zero_frame ref user code (BitVec.toNat_inj.mp zero) (row.2.1 _ rfl) i ready
    exact finish run (read same) next rip (by decide) ((keep 4).trans (stack.trans (by rw [zero]; rfl)))
      (keep 3) (StatusReads.same same)
      (setup_jcc ref code ready setup edge (show s.RIP = 0x4037b3 from BitVec.toNat_inj.mp zero) 4 0xc8b (by
        apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x37b3 6
        all_goals decide +kernel) (by decide +kernel) (by decide)) nofun
  · have access : Accessible .Memory_Write s.external 0x44e000 1 := by
      apply mem.access ref _ (.inr rfl)
      intro index lt
      have : index = 0 := by omega
      subst index; decide
    obtain ⟨_,run,rip,store,next,keep⟩ := fork_flag_store ref user image i ready (BitVec.toNat_inj.mp flag) access
    exact finish run (mem.store ref (by decide) store) next rip (by decide) ((keep 4).trans (stack.trans (by rw [flag]; rfl)))
      (keep 3) (StatusReads.flag store)
      (setup_flag ref code ready setup edge (BitVec.toNat_inj.mp flag) access) nofun
  · have row := arm_source (k := 0) (regs := {base := true}) held ref loadIn (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,bytes,_⟩ := row.2.2.2.2.1 rfl
    obtain ⟨_,run,rip,same,next,_,keep⟩ := descriptor_load_step .input ref user image i ready (BitVec.toNat_inj.mp loadIn)
      (BitVec.toNat_inj.mp bx) 2 bytes
    exact finish run (read same) next rip (by decide +kernel) ((keep 4 (by decide)).trans (stack.trans (by rw [loadIn]; rfl)))
      (keep 3 (by decide)) (StatusReads.same same)
      (setup_descriptor ref code ready setup edge .input (BitVec.toNat_inj.mp loadIn) (BitVec.toNat_inj.mp bx) 2 bytes) nofun
  · exact simple DupCall.input.mark (BitVec.toNat_inj.mp mark) 0x404455 (BitVec.toNat_inj.mp mark) rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · exact simple DupCall.input.compare (BitVec.toNat_inj.mp compare) 0x404458 (BitVec.toNat_inj.mp compare) rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · have row := arm_source (k := 0) (regs := {zf := some false,rdi := some 2,base := true}) held ref jump
      (by decide +kernel) (by decide +kernel)
    let disp : BitVec 32 := 0x1953
    have text : ∀ x ∈ codeRange 0x404458 (0x0f :: jccOpcode32 4 :: immBytes 32 disp), x ∈ Img.code := by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x4458 6
      all_goals decide +kernel
    obtain ⟨_,run,rip,same,next,keep⟩ := branch_to_reporter ref user image i ready 0x404458 4 disp
      (BitVec.toNat_inj.mp jump) (by decide +kernel) text (by decide +kernel)
    have clear : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := row.2.1 _ rfl
    rw [condHolds_4,clear] at rip
    exact finish run (read same) next rip (by decide) ((keep 4).trans (stack.trans (by rw [jump]; rfl)))
      (keep 3) (StatusReads.same same)
      (setup_jcc ref code ready setup edge (show s.RIP = 0x404458 from BitVec.toNat_inj.mp jump) 4 disp text
        (by decide +kernel) (by decide +kernel)) nofun
  · have row := arm_source (k := 0) (regs := {base := true,rdi := some 2}) held ref loadOut (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,_,bytes⟩ := row.2.2.2.2.1 rfl
    obtain ⟨_,run,rip,same,next,_,keep⟩ := descriptor_load_step .output ref user image i ready (BitVec.toNat_inj.mp loadOut)
      (BitVec.toNat_inj.mp bx) 5 bytes
    exact finish run (read same) next rip (by decide +kernel) ((keep 4 (by decide)).trans (stack.trans (by rw [loadOut]; rfl)))
      (keep 3 (by decide)) (StatusReads.same same)
      (setup_descriptor ref code ready setup edge .output (BitVec.toNat_inj.mp loadOut) (BitVec.toNat_inj.mp bx) 5 bytes) nofun
  · exact simple DupCall.input.setTarget (BitVec.toNat_inj.mp target) 0x404467 (BitVec.toNat_inj.mp target) rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · obtain ⟨_,run,rip,sp,memory,next,_⟩ := mem.dup_call .input held ref i ready (BitVec.toNat_inj.mp call)
      (stack.trans (by rw [call]; rfl))
    have savedStatus := dupCall_status .input mem ref ready (BitVec.toNat_inj.mp call)
      (stack.trans (by rw [call]; rfl)) run
    exact finish run memory next rip (by decide) sp savedStatus.1 savedStatus.2
      (setup_call ref code ready setup edge .input (BitVec.toNat_inj.mp call) (stack.trans (by rw [call]; rfl)) mem) nofun

  · exact simple DupInstruction.clearRdx.row (BitVec.toNat_inj.mp rdx) 0x400182 (BitVec.toNat_inj.mp rdx)
      rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · exact simple DupInstruction.clearR10.row (BitVec.toNat_inj.mp r10) 0x400185 (BitVec.toNat_inj.mp r10)
      rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · exact simple DupInstruction.clearR8.row (BitVec.toNat_inj.mp r8) 0x400188 (BitVec.toNat_inj.mp r8)
      rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · exact simple DupInstruction.clearR9.row (BitVec.toNat_inj.mp r9) 0x40018b (BitVec.toNat_inj.mp r9)
      rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) nofun
  · exact simple DupInstruction.number.row (BitVec.toNat_inj.mp setNumber) 0x400190 (BitVec.toNat_inj.mp setNumber)
      rfl rfl (of_decide_eq_true rfl) rfl rfl (by decide) (fun _ _ holds => congrArg BitVec.toNat (show _ = (33 : BitVec 64) from holds.writes))

/-- The copied text, BSS and restored CPU survive the fork return, the BSS flag
store, and the wrapper up to SYSCALL, where RAX contains 33. -/
theorem ForkHead.state {tid h s w} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w)
    (prior : ForkSources h) :
    ForkMemory s tid ∧ (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ s.RIP.toNat ∈ 0x400190 :: headPcs ∧
      stackPtr s = headStack s.RIP.toNat ∧ VM.SyscallSetup s ∧ AtDupNumber s ∧
      ∀ t, s.external.task? tid = some t → t.signalPending = false := by
  induction span generalizing w with
  | start first =>
    obtain ⟨pc,mem,ready,setup,stack,quiet⟩ := first.state inv prior
    refine ⟨mem,ready,by rw [pc]; decide,by rw [pc]; exact stack,setup,?_,quiet⟩
    intro issue
    rw [issue] at pc
    contradiction
  | @current h s u picked es before selected ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨w,old⟩ := inv.prefix h.length e (by simp [e])
    have old : Invariant installed h s w := by simpa [e] using old
    have result := ih old (fun {pre f tail} split => prior (tail := tail ++ [e]) (by simp [e,split]))
    have step := Cleanup.reached_member_step inv.reached (show e ∈ h ++ [e] by simp)
    have same : u = s := (Procs.schedule_current_identity selected step).1
    exact same ▸ result
  | @network h s u id event es before ih =>
    let e : Edge := ⟨s,.network id event,u,es⟩
    obtain ⟨w,old⟩ := inv.prefix h.length e (by simp [e])
    have old : Invariant installed h s w := by simpa [e] using old
    obtain ⟨mem,ready,pc,stack,setup,number,quiet⟩ := ih old (fun {pre f tail} split => prior (tail := tail ++ [e]) (by simp [e,split]))
    have edge := Cleanup.reached_member_step inv.reached (show e ∈ h ++ [e] by simp)
    have cpu := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view edge)
    have same := congrArg (fun x : KernelState => {x with external := u.external}) cpu
    change u = {s with external := u.external} at same
    have tasks := (network_child_tables edge).1
    exact ⟨mem.network edge,fun i => same ▸ EngineProjection.ready_replaceKernel s u.external _ _ (ready i),
      (congrArg (fun x : KernelState => x.RIP.toNat) same) ▸ pc,by rw [same]; exact stack,
      by rw [same]; exact setup.external _,by rw [same]; exact number,fun t hit => quiet t ((congrArg (fun m => m.get? tid) tasks).symm.trans hit)⟩
  | @run h s u i es before ref gate pc ih =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨w,old⟩ := inv.prefix h.length e (by simp [e])
    have old : Invariant installed h s w := by simpa [e] using old
    obtain ⟨mem,ready,_,stack,setup,_,quiet⟩ := ih old (fun {pre f tail} split => prior (tail := tail ++ [e]) (by simp [e,split]))
    have edge := Cleanup.reached_member_step inv.reached (show e ∈ h ++ [e] by simp)
    obtain ⟨_,_,_,track,_⟩ := prior (pre := h) (e := e) (tail := []) rfl
    obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation track old.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
    have rows : ∀ n ∈ headPcs, ∃ r ∈ armRows, r.1 = n := by decide +kernel
    obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
      ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate (rows _ pc)
    obtain ⟨⟨memory,next,atPc,sp,control,number⟩,_,tasks,_⟩ := head_result walk.last ref mem (ready i) stack setup pc edge
    exact ⟨memory,fun _ => ReadyToStepAt.of_inputs next,atPc,sp,control,number,
      fun t hit => quiet t ((congrArg (fun m => m.get? tid) tasks).symm.trans hit)⟩

theorem ForkHead.facts {tid h s w} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧
      s.RIP.toNat ∈ 0x400190 :: headPcs ∧ stackPtr s = headStack s.RIP.toNat ∧ VM.SyscallSetup s ∧ AtDupNumber s := by
  obtain ⟨mem,ready,pc,stack,setup,number,_⟩ := span.state other inv prior
  exact ⟨mem,ready,pc,stack,setup,number⟩

/-- The fork saved RBX and its four-byte descriptor survive the child's
dispatcher and wrapper, including the flag write and the CALL stack push. -/
theorem ForkHead.status {h s w tid} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    s.regValue .rbx = 0x44e040 ∧ ForkStatusWord h s tid := by
  induction span generalizing w with
  | start first => exact ⟨first.base inv prior,first.statusWord inv prior⟩
  | @current h s u picked es before selected ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨base,word⟩ := ih src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.schedule picked) = .next u es := (last_segment inv.reached).1
    exact ⟨(Procs.schedule_current_identity selected step).1 ▸ base,
      word.schedule (prior (pre := h) (e := e) (tail := []) rfl).1 step⟩
  | @network h s u id ev es before ih =>
    let e : Edge := ⟨s,.network id ev,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨base,word⟩ := ih src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.network id ev) = .next u es := (last_segment inv.reached).1
    have cpu : u.regValue .rbx = s.regValue .rbx := congrArg
      (fun v : EngineProjection.EngineSocketView => v.machine.regValue .rbx) (EngineProjection.network_view step)
    exact ⟨cpu.trans base,word.network step⟩
  | @run h s u i es before ref gate pc ih =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    have archive : ForkSources h := fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])
    obtain ⟨base,word⟩ := ih src archive
    obtain ⟨mem,ready,_,stack,setup,_⟩ := before.facts other src archive
    obtain ⟨_,_,_,track,_⟩ := prior (pre := h) (e := e) (tail := []) rfl
    obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation track src.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
    have rows : ∀ n ∈ headPcs, ∃ r ∈ armRows, r.1 = n := by decide +kernel
    obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
      ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate (rows _ pc)
    obtain ⟨_,_,_,keep,reads⟩ := head_result walk.last ref mem (ready i) stack setup pc (last_segment inv.reached).1
    exact ⟨keep.trans base,word.step reads⟩

/-- Execute the next child row on this prefix, including the byte store at
0x404444 in the writable BSS copied at the fork. -/
theorem ForkHead.run_next {h s w tid} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4) (i : StepInputs) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ RecordedPhase (h ++ [⟨s,.run i,u,[]⟩]) u tid ph := by
  obtain ⟨memory,ready,pc,stack,setup,number⟩ := span.facts other inv prior
  have image := (memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have inside : ∀ n ∈ 0x400190 :: headPcs, ∃ row ∈ armRows, row.1 = n := by decide +kernel
  have atArm := inside _ pc
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate atArm
  have aside (a : BitVec 64) (apart : a.toNat ∉ 0x400190 :: headPcs) (ip : s.RIP = a) : False := apart (ip ▸ pc)
  have access : Accessible .Memory_Write s.external 0x44e000 1 := by
    apply memory.access ref _ (.inr rfl)
    intro index lt
    have : index = 0 := by omega
    subst index; decide
  obtain ⟨u,next,run,change,held,_⟩ := fork_dup_run walk.last ref (user_execution_lookup ref) image i (ready i)
    (fun ip => ⟨setup,by
      intro r saved _
      cases Option.some.inj ((resume_live ref).symm.trans saved)
      exact number ip⟩) (fun _ => access)
    (fun k ip => by
      have ptr : pushAddr s = 0x4479c8 := by
        rw [pushAddr,stack,ip]
        cases k <;> decide +kernel
      rw [ptr]
      refine ⟨by decide,memory.access ref _ (.inr rfl) ?_⟩
      have inside : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val) := by decide +kernel
      exact fun n lt => inside ⟨n,lt⟩)
    (fun k ip => (aside _ (by cases k <;> decide) ip).elim) atArm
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

/-- The first issued call on this fork path is the measured dup2 wrapper. All the
preceding rows complete in user mode, including both conditional branches and the CALL. -/
theorem ForkHead.issue {h s w tid i mid} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (issued : Attempt.run P s ref i = .syscall mid) :
    s.RIP = 0x400190 ∧ (Engine.syscallNumber (Machine.ThreadContext.capture s)).toNat = 33 ∧
      ReadyToStepAt i.tsc i.pageFaultPresent s ∧ VM.SyscallSetup s ∧ CodeAt s.external s.RIP [0x0f,0x05] := by
  obtain ⟨memory,ready,pos,stack,setup,number⟩ := span.facts other inv prior
  rcases List.mem_cons.mp pos with atIp | ordinary
  · have pc : s.RIP = 0x400190 := BitVec.toNat_inj.mp atIp
    have rax : ((Machine.ThreadContext.capture s).get .rax).toNat = 33 := number pc
    exact ⟨pc,by simp [Engine.syscallNumber,BitVec.toNat_setWidth,rax],ready i,setup,
      (wrapper_code .dup2 ref (memory ref.task (TaskAt.lookup ref.toTaskAt)).1 atIp).1⟩
  obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  have inside : ∀ n ∈ headPcs, ∃ row ∈ armRows, row.1 = n := by decide +kernel
  obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate (inside _ ordinary)
  obtain ⟨u,_,run,_⟩ := span.run_next other inv prior old ref gate i
  obtain ⟨_,⟨owner,lookup,completed⟩,_⟩ := head_result walk.last ref memory (ready i) stack setup ordinary run
  cases Option.some.inj (lookup.symm.trans (user_execution_lookup ref))
  cases issued.symm.trans completed

end ProvableZdr.Gate.Proof.Extra.ChildTrack
