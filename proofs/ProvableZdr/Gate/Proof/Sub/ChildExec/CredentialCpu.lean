import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialStore
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameRun

/-! The instruction cases follow ChildSetupFrameRun.self_run. Here each case
retains both CONFIG words, including the child-visible effects of CALL and SYSCALL. -/
namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack CallSetup Sub.ChildExecPath Sub.ChildExecPath.PathState

section
variable {s u : KernelState} {tid p} {i : StepInputs} {es : List Event}
    (frame : SessionFrame s tid p) (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es)

include path ref step

private theorem ordinary (site : FastEffectSite) (pc : s.RIP = site.pc) (guard : site.pre (attemptState s i.bits))
    (same : (applyWrites s (site.effect (attemptState s i.bits)).writes).external = s.external)
    : SameIds s u tid := by
  obtain ⟨_, ran, _, _, written⟩ := census_run site ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc guard
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ext := written.trans same
  exact .same ext

private theorem jump {addr} (form : JumpForm) (pc : s.RIP = addr) (checked : form.check addr = true) :
    SameIds s u tid := by
  obtain ⟨_, ran, _, same, _, _⟩ := region_jump form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc checked
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact .same same

private theorem ret {addr} (pc : s.RIP = addr) (inner : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) : SameIds s u tid := by
  obtain ⟨_, ran, same, _⟩ := ret_run_frame path ref pc inner text i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact .same same

private theorem call {addr dest : BitVec 64} {disp : BitVec 32} (pc : s.RIP = addr) (outer : 0x401000 ≤ addr.toNat)
    (inner : dest.toNat < 0x401000) (target : branchTarget addr 5 (disp.signExtend 64) = dest)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (free : refusalFree (encodeCallRel32 disp) = true) : SameIds s u tid := by
  obtain ⟨_, ran, written, _⟩ := call_run_frame path ref pc outer inner target text free i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact .call _ written

private theorem issue (pc : s.RIP.toNat ∈ setupSysPcs) : SameIds s u tid := by
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans (issue_pending path ref pc i))
  let en := Syscall.entryOf (attemptState s i.bits)
  let mid := Syscall.pending s tid ref.task i.bits
  let t := {ref.task with phase := Task.Phase.syscall en}
  have hit : mid.external.task? tid = some t := by simp [mid, t, en, Syscall.pending, Syscall.entryOf, task?_setTask]
  intro kind j
  change taskByte mid tid _ = _
  simp only [taskByte,hit,TaskAt.lookup ref.toTaskAt,Option.bind_eq_bind,Option.bind_some]
  rfl

local macro "linear_cases" op:Lean.Parser.Tactic.elimTarget "using" t:tacticSeq : tactic =>
  `(tactic| (cases $op with
    | none => $t
    | some op =>
      cases op with
      | mark k | compare k | target k | testResult k => cases k <;> ($t)
      | wrapper kind => cases kind <;> ($t)
      | stdoutSource | stderrSource => $t))

private theorem linear (op : Option DupLinear) (pc : s.RIP = (armLinearRow op).pc) : SameIds s u tid := by
  apply ordinary path ref step (armLinearRow op) pc
  · linear_cases op using exact pc
  · linear_cases op using rfl

private theorem flag (pc : s.RIP = 0x404444) : SameIds s u tid := by
  have access : Accessible .Memory_Write s.external 0x44e000 1 := path.storage.memory.access ref _ (.inr rfl)
    (fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x44e000 + k.val)) ⟨j, hj⟩)
  obtain ⟨_, ran, _, written, _, _⟩ := fork_flag_store ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact .flag written

include frame in
private theorem load (kind : DescriptorLoad) (pc : s.RIP = kind.row.pc) (word : BitVec 32)
    (bytes : taskBytes s tid kind.addr.toNat (leBytes 4 word.toNat)) : SameIds s u tid := by
  have base := (frame _ (resume_live ref)).1
  obtain ⟨_, ran, _, same, _, _, _⟩ := descriptor_load_step kind ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc (BitVec.toNat_inj.mp base) word bytes
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact .same same

include frame in
private theorem arm {j} (held : Holds rules tid p (.setup j) s)
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : SameIds s u tid := by
  obtain ⟨row, member, site⟩ := atPc
  obtain ⟨op, addr⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.classified) member
  have pc := BitVec.toNat_inj.mp (addr.trans site).symm
  have retText (a : BitVec 64) (loc : a = 0x400216 ∨ a = 0x400192) : ∀ x ∈ codeRange a [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      (a.toNat - 0x400000) 1
    all_goals rcases loc with rfl | rfl <;> decide +kernel
  cases op with
  | forkRet => exact ret path ref step pc (by decide) (retText _ (.inl rfl))
  | ret => exact ret path ref step pc (by decide) (retText _ (.inr rfl))
  | forkBranch b =>
    cases b with
    | test => exact linear path ref step none pc
    | sign => exact jump path ref step (.jcc32 8 0x2ae) pc (by decide +kernel)
    | zero => exact jump path ref step (.jcc32 4 0xc8b) pc (by decide +kernel)
  | flag => exact flag path ref step pc
  | input =>
    have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    exact load frame path ref step .input pc 2 (row.2.2.2.2.1 rfl).2.1
  | output =>
    have row := arm_source (k := 0) (regs := {base := true, rdi := some 2}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    exact load frame path ref step .output pc 5 (row.2.2.2.2.1 rfl).2.2
  | mark k => exact linear path ref step (some (.mark k)) pc
  | compare k => exact linear path ref step (some (.compare k)) pc
  | target k => exact linear path ref step (some (.target k)) pc
  | stdoutSource => exact linear path ref step (some .stdoutSource) pc
  | stderrSource => exact linear path ref step (some .stderrSource) pc
  | wrapper d => exact linear path ref step (some (.wrapper d)) pc
  | testResult k => exact linear path ref step (some (.testResult k)) pc
  | jump k =>
    apply jump path ref step (.jcc32 4 (((0x405db1 : BitVec 64) - (k.jump + 6)).setWidth 32)) pc
    cases k <;> decide +kernel
  | sign k =>
    apply jump path ref step (.jcc32 8 (((0x405db1 : BitVec 64) - (k.signPc + 6)).setWidth 32)) pc
    cases k <;> decide +kernel
  | call k =>
    apply call (dest := 0x400180) (disp := k.disp) path ref step pc _ _ _
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) k)
    all_goals cases k <;> decide +kernel
  | issue => exact issue path ref step (by rw [pc]; decide +kernel)

private theorem bodyStep {addr site} (found : postBody? addr = some site) (held : Holds rules tid p (.setup 3) s)
    (pc : s.RIP.toNat = addr) : SameIds s u tid := by
  have high : 0x401000 ≤ addr := by
    unfold postBody? at found
    split at found <;> cases found <;> decide
  have sp := path.stack_at ref
  rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr high)] at sp
  have access := body_access found sp (fun use => (path.regs.live ref).1 (pc ▸ use))
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody ProvableZdr.Gate.Proof.Sub.ChildExecPath.inside_read)
      path.storage.memory ref)
  obtain ⟨_,ran,_,_,_,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact SameIds.body found sp written

private theorem post (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) : SameIds s u tid := by
  rcases region with ⟨_, atBody⟩ | ⟨w, wm, _, _, _, ⟨_, pos⟩ | ⟨bad, _⟩⟩
  · have cover := post_body_coverage _ atBody
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at cover
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at cover
    rcases cover with body | wrapper | branch
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp body
      exact bodyStep path ref step found held rfl
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp wrapper
      exact call path ref step rfl ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameRun ProvableZdr.Gate.Proof.Sub.ChildExecPath.SessionFrame.call_bounds) found).1 ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameRun ProvableZdr.Gate.Proof.Sub.ChildExecPath.SessionFrame.call_bounds) found).2 site.target site.text site.allowed
    · obtain ⟨site, found⟩ := Option.isSome_iff_exists.mp branch
      exact jump path ref step site.form rfl site.checked
  · obtain ⟨svc, kind, eq⟩ := wrapper_service .post wm
    rw [← eq] at pos
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | «ends» | line
    · apply issue path ref step
      rw [sys]
      cases svc <;> first | decide +kernel | contradiction
    · let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
      have pc : s.RIP = addr := BitVec.toNat_inj.mp (ends.trans (by cases svc <;> rfl))
      apply ret path ref step pc (by cases svc <;> decide +kernel)
      exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
    · obtain ⟨site, found, _⟩ := Option.map_eq_some_iff.mp line
      have pc := BitVec.toNat_inj.mp site.pc.symm
      apply ordinary path ref step site.row pc (site.guard _ pc) (site.external _ _)
  · cases bad

include frame in
/-- Every CPU step of the selected child in setup preserves the two CONFIG fields. -/
theorem self_run_ids {j} (held : Holds rules tid p (.setup j) s) : SameIds s u tid := by
  rcases held.1.1 _ (resume_live ref) with ⟨_, row, member, atRow, _⟩ | ⟨bad, _⟩ | ⟨stage, region⟩
  · exact arm frame path ref step held ⟨row, member, atRow⟩
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post path ref step held region

end
end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
