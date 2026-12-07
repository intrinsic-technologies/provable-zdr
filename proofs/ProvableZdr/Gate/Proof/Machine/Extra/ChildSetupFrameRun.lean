import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.SessionFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack CallSetup PathState

private theorem call_bounds {addr site} (found : postCall? addr = some site) :
    0x401000 ≤ addr.toNat ∧ site.entry.toNat < 0x401000 := by
  unfold postCall? at found
  split at found <;> cases found <;> decide +kernel

private theorem wrapper_rbx {addr site} (found : wrapperLine? addr = some site) :
    Component.reg 3 ∉ (site.row.effect default).components := by
  unfold wrapperLine? at found
  split at found <;> cases found <;> decide +kernel

section
variable {s u : KernelState} {tid p} {i : StepInputs} {es : List Event}
    (frame : SessionFrame s tid p) (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es)

include frame path ref step

private theorem ordinary (site : FastEffectSite) (pc : s.RIP = site.pc) (guard : site.pre (attemptState s i.bits))
    (same : (applyWrites s (site.effect (attemptState s i.bits)).writes).external = s.external)
    (apart : Component.reg 3 ∉ (site.effect (attemptState s i.bits)).components) : SessionFrame u tid p := by
  obtain ⟨_, ran, _, effect, written⟩ := census_run site ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc guard
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ext := written.trans same
  exact frame.of_live ref (live_frame ref ext) (effect.agrees.agree (.reg 3) apart rfl) (.same ext)

private theorem jump {addr} (form : JumpForm) (pc : s.RIP = addr) (checked : form.check addr = true) :
    SessionFrame u tid p := by
  obtain ⟨_, ran, _, same, keep, _⟩ := region_jump form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc checked
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact frame.of_live ref (live_frame ref same) (keep 3) (.same same)

private theorem ret {addr} (pc : s.RIP = addr) (inner : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) : SessionFrame u tid p := by
  obtain ⟨_, ran, same, keep⟩ := ret_run_frame path ref pc inner text i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact frame.of_live ref (live_frame ref same) keep (.same same)

private theorem call {addr dest : BitVec 64} {disp : BitVec 32} (pc : s.RIP = addr) (outer : 0x401000 ≤ addr.toNat)
    (inner : dest.toNat < 0x401000) (target : branchTarget addr 5 (disp.signExtend 64) = dest)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (free : refusalFree (encodeCallRel32 disp) = true) : SessionFrame u tid p := by
  obtain ⟨_, ran, written, keep⟩ := call_run_frame path ref pc outer inner target text free i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨_, back⟩ := memStore_kernel_eq s.external 0x4479c8 (addr+5)
  exact frame.of_live ref (live_frame ref (written.trans back)) keep (.call _ written)

private theorem issue (pc : s.RIP.toNat ∈ setupSysPcs) : SessionFrame u tid p := by
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans (issue_pending path ref pc i))
  let en := Syscall.entryOf (attemptState s i.bits)
  let mid := Syscall.pending s tid ref.task i.bits
  let t := {ref.task with phase := Task.Phase.syscall en}
  have hit : mid.external.task? tid = some t := by simp [mid, t, en, Syscall.pending, Syscall.entryOf, task?_setTask]
  have view : taskResume? mid tid = some ⟨true, en.returnPoint.rip.toNat, en.context⟩ := by simp [taskResume?, hit, t]
  apply frame.transport
  · intro r hr
    cases Option.some.inj (view.symm.trans hr)
    refine ⟨_, resume_live ref, ?_⟩
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[3] = s.GPR[3]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide)]
  · intro r hr j
    change taskByte mid tid _ = _
    simp only [taskByte, hit, TaskAt.lookup ref.toTaskAt, Option.bind_eq_bind, Option.bind_some]
    rfl

local macro "linear_cases" op:Lean.Parser.Tactic.elimTarget "using" t:tacticSeq : tactic =>
  `(tactic| (cases $op with
    | none => $t
    | some op =>
      cases op with
      | mark k | compare k | target k | testResult k => cases k <;> ($t)
      | wrapper kind => cases kind <;> ($t)
      | stdoutSource | stderrSource => $t))

private theorem linear (op : Option DupLinear) (pc : s.RIP = (armLinearRow op).pc) : SessionFrame u tid p := by
  apply ordinary frame path ref step (armLinearRow op) pc
  · linear_cases op using exact pc
  · linear_cases op using rfl
  · linear_cases op using exact of_decide_eq_true rfl

private theorem flag (pc : s.RIP = 0x404444) : SessionFrame u tid p := by
  have access : Accessible .Memory_Write s.external 0x44e000 1 := path.storage.memory.access ref _ (.inr rfl)
    (fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x44e000 + k.val)) ⟨j, hj⟩)
  obtain ⟨_, ran, _, written, _, keep⟩ := fork_flag_store ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact frame.of_live ref (live_frame ref (written.trans (LinuxUserProofs.Memory.writeByte_eq _ _ _)))
    (keep 3) (.flag written)

private theorem load (kind : DescriptorLoad) (pc : s.RIP = kind.row.pc) (word : BitVec 32)
    (bytes : taskBytes s tid kind.addr.toNat (leBytes 4 word.toNat)) : SessionFrame u tid p := by
  have base := (frame _ (resume_live ref)).1
  obtain ⟨_, ran, _, same, _, _, keep⟩ := descriptor_load_step kind ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc (BitVec.toNat_inj.mp base) word bytes
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact frame.of_live ref (live_frame ref same) (keep 3 (by cases kind <;> decide)) (.same same)

private theorem arm {j} (held : Holds rules tid p (.setup j) s)
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : SessionFrame u tid p := by
  obtain ⟨row, member, site⟩ := atPc
  obtain ⟨op, addr⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.classified) member
  have pc := BitVec.toNat_inj.mp (addr.trans site).symm
  have retText (a : BitVec 64) (loc : a = 0x400216 ∨ a = 0x400192) : ∀ x ∈ codeRange a [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      (a.toNat - 0x400000) 1
    all_goals rcases loc with rfl | rfl <;> decide +kernel
  cases op with
  | forkRet => exact ret frame path ref step pc (by decide) (retText _ (.inl rfl))
  | ret => exact ret frame path ref step pc (by decide) (retText _ (.inr rfl))
  | forkBranch b =>
    cases b with
    | test => exact linear frame path ref step none pc
    | sign => exact jump frame path ref step (.jcc32 8 0x2ae) pc (by decide +kernel)
    | zero => exact jump frame path ref step (.jcc32 4 0xc8b) pc (by decide +kernel)
  | flag => exact flag frame path ref step pc
  | input =>
    have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    exact load frame path ref step .input pc 2 (row.2.2.2.2.1 rfl).2.1
  | output =>
    have row := arm_source (k := 0) (regs := {base := true, rdi := some 2}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    exact load frame path ref step .output pc 5 (row.2.2.2.2.1 rfl).2.2
  | mark k => exact linear frame path ref step (some (.mark k)) pc
  | compare k => exact linear frame path ref step (some (.compare k)) pc
  | target k => exact linear frame path ref step (some (.target k)) pc
  | stdoutSource => exact linear frame path ref step (some .stdoutSource) pc
  | stderrSource => exact linear frame path ref step (some .stderrSource) pc
  | wrapper d => exact linear frame path ref step (some (.wrapper d)) pc
  | testResult k => exact linear frame path ref step (some (.testResult k)) pc
  | jump k =>
    apply jump frame path ref step (.jcc32 4 (((0x405db1 : BitVec 64) - (k.jump + 6)).setWidth 32)) pc
    cases k <;> decide +kernel
  | sign k =>
    apply jump frame path ref step (.jcc32 8 (((0x405db1 : BitVec 64) - (k.signPc + 6)).setWidth 32)) pc
    cases k <;> decide +kernel
  | call k =>
    apply call (dest := 0x400180) (disp := k.disp) frame path ref step pc _ _ _
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) k)
    all_goals cases k <;> decide +kernel
  | issue => exact issue frame path ref step (by rw [pc]; decide +kernel)

private theorem post (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) : SessionFrame u tid p := by
  rcases region with ⟨_, atBody⟩ | ⟨w, wm, _, _, _, ⟨_, pos⟩ | ⟨bad, _⟩⟩
  · have cover := post_body_coverage _ atBody
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at cover
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at cover
    rcases cover with body | wrapper | branch
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp body
      exact SessionFrame.body found frame path held ref rfl step
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp wrapper
      exact call frame path ref step rfl (call_bounds found).1 (call_bounds found).2 site.target site.text site.allowed
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp branch
      exact jump frame path ref step site.form rfl site.checked
  · obtain ⟨svc, kind, eq⟩ := wrapper_service .post wm
    rw [← eq] at pos
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | «ends» | line
    · apply issue frame path ref step
      rw [sys]
      cases svc <;> first | decide +kernel | contradiction
    · let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
      have pc : s.RIP = addr := BitVec.toNat_inj.mp (ends.trans (by cases svc <;> rfl))
      apply ret frame path ref step pc (by cases svc <;> decide +kernel)
      exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
    · obtain ⟨site, found, _⟩ := Option.map_eq_some_iff.mp line
      have pc := BitVec.toNat_inj.mp site.pc.symm
      apply ordinary frame path ref step site.row pc (site.guard _ pc) (site.external _ _)
      rw [site.fixed]
      exact wrapper_rbx found
  · cases bad

/-- Every selected setup instruction preserves the fork's session register and status bytes,
including the pending syscall context. -/
theorem self_run {j} (held : Holds rules tid p (.setup j) s) : SessionFrame u tid p := by
  rcases held.1.1 _ (resume_live ref) with ⟨_, row, member, atRow, _⟩ | ⟨bad, _⟩ | ⟨stage, region⟩
  · exact arm frame path ref step held ⟨row, member, atRow⟩
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post frame path ref step held region

theorem self_run_saved {j} (held : Holds rules tid p (.setup j) s) (old : SavedOperands s tid p)
    (small : p.statusFd < 8) : SessionFrame u tid p ∧ SavedOperands u tid p := by
  obtain ⟨base, word⟩ := frame _ (resume_live ref)
  have facts := setup_run_facts path held ref base word old.dupNumber old.serviceNumbers
  obtain ⟨_, _, ran, _, _, saved⟩ := preexec_run (.setup j) held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) facts small
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact ⟨self_run frame path ref step held, saved⟩

end
end ProvableZdr.Gate.Proof.Sub.ChildExecPath.SessionFrame
