import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkDecisions
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

/-! # Progress of the setup child from its path state

`PathState.child_run` follows a given run step. This module produces that step:
from the same per-row facts, a selected setup child at any arm or post row
takes a modeled step, so its run neither gaps nor stops without a signal. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack CallSetup

/-- The selected task's run decision takes a step. -/
def Runs (s : KernelState) (i : StepInputs) : Prop := ∃ u es, Engine.step P s (.run i) = .next u es

private theorem sys_text {pc} (atPC : pc ∈ setupSysPcs) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 pc) [0x0f,0x05], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (pc - 0x400000) 2
  all_goals simp only [setupSysPcs,List.mem_cons,List.not_mem_nil,or_false] at atPC
  all_goals rcases atPC with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem issue_pending {s : KernelState} {tid} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (atPC : s.RIP.toNat ∈ setupSysPcs) (i : StepInputs) :
    Engine.step P s (.run i) = .next (Syscall.pending s tid ref.task i.bits) [] := by
  have hit := TaskAt.lookup ref.toTaskAt
  have ready := old.cpu.ready ref i
  have setup := (old.cpu.cpu _ hit).2
  have code := VM.codeIn_of_space ref.selected hit rfl (old.storage.memory _ hit).1
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := by
    intro x mem
    have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
    exact code x (sys_text atPC x (by rw [repr]; exact mem))
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  exact Syscall.engineStep_syscall s tid ref.task i ref.selected hit (Procs.user_of_isUser ref.user)
    ref.spacePresent ready setup.lstar setup.sce bytes low

theorem issue_runs {s : KernelState} {tid} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (atPC : s.RIP.toNat ∈ setupSysPcs) (i : StepInputs) :
    Runs s i := ⟨_, _, issue_pending old ref atPC i⟩

theorem ret_run_frame {s : KernelState} {tid addr} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (inside : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧ u.regValue .rbx = s.regValue .rbx := by
  have inner : s.RIP.toNat < 0x401000 := pc ▸ inside
  obtain ⟨ret,member,word⟩ := (old.stack _ (resume_live ref)).2 inner
  have source : stackPtr s = 0x4479c8 := by
    rw [old.stack_at ref,setupSp,ite_eq_left inner]
  let target := BitVec.ofNat 64 ret
  have bounds := (by decide +kernel : ∀ a ∈ setupReturns, 0x401000 ≤ a ∧ a < 0x407000 ∧ a ∉ configUses ∧ a ∉ pathUses) _ member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by have := bounds.2.1; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [source,repr]; exact word)
  have hit := TaskAt.lookup ref.toTaskAt
  have code := VM.codeIn_of_space ref.selected hit rfl (old.storage.memory _ hit).1
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by
    rw [repr]; unfold LinuxUserProofs.Memory.userLimit; have := bounds.2.1; omega
  obtain ⟨v,run,_,same,_,_,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref) (old.cpu.ready ref i) pc
    (fun x h => code x (text x h)) (by unfold LinuxUserProofs.Memory.userLimit; omega) read saved low
  exact ⟨v, run, same, keep 3 (by decide)⟩

theorem ret_runs {s : KernelState} {tid addr} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (inside : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) (i : StepInputs) : Runs s i := by
  obtain ⟨u, run, _⟩ := ret_run_frame old ref pc inside text i
  exact ⟨u, _, run⟩

theorem jump_runs {s : KernelState} {tid} {addr : BitVec 64} (f : JumpForm) (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (checked : f.check addr = true)
    (i : StepInputs) : Runs s i := by
  obtain ⟨v,run,_⟩ := region_jump f ref (user_execution_lookup ref) (old.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
    i (old.cpu.ready ref i) pc checked
  exact ⟨_,_,run⟩

theorem census_runs (row : FastEffectSite) {s : KernelState} {tid} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = row.pc) (i : StepInputs)
    (pre : row.pre (attemptState s i.bits)) : Runs s i := by
  obtain ⟨v,run,_⟩ := census_run row ref (user_execution_lookup ref) (old.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
    i (old.cpu.ready ref i) pc pre
  exact ⟨_,_,run⟩

theorem call_run_frame {s : KernelState} {tid addr dest} {disp : BitVec 32} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (outer : 0x401000 ≤ addr.toNat) (wrapper : dest.toNat < 0x401000)
    (atDest : branchTarget addr 5 (disp.signExtend 64) = dest)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (free : refusalFree (encodeCallRel32 disp) = true) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = memStore s.external 0x4479c8 (addr+5) ∧
      u.regValue .rbx = s.regValue .rbx := by
  have sp := old.stack_at ref
  rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr outer)] at sp
  have push : pushAddr s = 0x4479c8 := by rw [pushAddr,sp]; decide
  have room : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit := by rw [push]; decide
  have writable : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    apply old.storage.memory.access ref _ (.inr rfl)
    rw [push]
    exact fun j hj => (by decide +kernel : ∀ k : Fin 8, Pid1BssAddress (0x4479c8+k.val)) ⟨j,hj⟩
  have low : (branchTarget addr 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit := by
    rw [atDest]; unfold LinuxUserProofs.Memory.userLimit; omega
  obtain ⟨v,ran,_,_,store,_,_,keep⟩ := child_call_rel32 ref (user_execution_lookup ref)
    (old.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (old.cpu.ready ref i) pc text free low room writable
  exact ⟨v, ran, push ▸ store, keep 3 (by decide)⟩

theorem call_runs {s : KernelState} {tid addr dest} {disp : BitVec 32} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (outer : 0x401000 ≤ addr.toNat) (wrapper : dest.toNat < 0x401000)
    (atDest : branchTarget addr 5 (disp.signExtend 64) = dest)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (free : refusalFree (encodeCallRel32 disp) = true) (i : StepInputs) : Runs s i := by
  obtain ⟨u, run, _⟩ := call_run_frame old ref pc outer wrapper atDest text free i
  exact ⟨u, _, run⟩

local macro "linear_cases" op:Lean.Parser.Tactic.elimTarget "using" t:tacticSeq : tactic =>
  `(tactic| (cases $op with
    | none => $t
    | some op =>
      cases op with
      | mark k | compare k | target k | testResult k => cases k <;> ($t)
      | wrapper kind => cases kind <;> ($t)
      | stdoutSource | stderrSource => $t))

theorem linear_runs {s : KernelState} {tid} (op : Option DupLinear) (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = (armLinearRow op).pc) (i : StepInputs) :
    Runs s i := by
  have guard : (armLinearRow op).pre (attemptState s i.bits) := by linear_cases op using exact pc
  exact census_runs _ old ref pc i guard

theorem load_runs {s : KernelState} {tid p j} (old : PathState s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (site : s.RIP = 0x40444b ∨ s.RIP = 0x40445e) (i : StepInputs) : Runs s i := by
  have image := (old.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have ready := old.cpu.ready ref i
  rcases site with pc | pc
  · have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,bytes,_⟩ := row.2.2.2.2.1 rfl
    obtain ⟨v,run,_⟩ := descriptor_load_step .input ref (user_execution_lookup ref) image i ready pc
      (BitVec.toNat_inj.mp bx) 2 bytes
    exact ⟨_,_,run⟩
  · have row := arm_source (k := 0) (regs := {base := true,rdi := some 2}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,_,bytes⟩ := row.2.2.2.2.1 rfl
    obtain ⟨v,run,_⟩ := descriptor_load_step .output ref (user_execution_lookup ref) image i ready pc
      (BitVec.toNat_inj.mp bx) 5 bytes
    exact ⟨_,_,run⟩

theorem flag_runs {s : KernelState} {tid} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = 0x404444) (i : StepInputs) : Runs s i := by
  have image := (old.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have access : Accessible .Memory_Write s.external 0x44e000 1 :=
    old.storage.memory.access ref _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x44e000+k.val)) ⟨j,hj⟩)
  obtain ⟨v,run,_⟩ := fork_flag_store ref (user_execution_lookup ref) image i (old.cpu.ready ref i) pc access
  exact ⟨_,_,run⟩

/-- Every arm row: the fork return, its branches and flag store, the two
descriptor loads and the three dup2 rounds with their wrapper. -/
theorem arm_runs {s : KernelState} {tid p j} (old : PathState s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) (i : StepInputs) : Runs s i := by
  obtain ⟨row,member,site⟩ := atPc
  obtain ⟨op,addr⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
    ProvableZdr.Gate.Proof.Extra.ChildTrack.classified) member
  have pc := BitVec.toNat_inj.mp (addr.trans site).symm
  have retText (a : BitVec 64) (at_ : a = 0x400216 ∨ a = 0x400192) : ∀ x ∈ codeRange a [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      (a.toNat-0x400000) 1
    all_goals rcases at_ with rfl | rfl <;> decide +kernel
  cases op with
  | forkRet => exact ret_runs old ref pc (by decide) (retText _ (.inl rfl)) i
  | forkBranch b =>
    cases b with
    | test => exact linear_runs none old ref pc i
    | sign => exact jump_runs (addr := 0x4037ad) (.jcc32 8 0x2ae) old ref pc (by decide +kernel) i
    | zero => exact jump_runs (addr := 0x4037b3) (.jcc32 4 0xc8b) old ref pc (by decide +kernel) i
  | flag => exact flag_runs old ref pc i
  | input => exact load_runs old held ref (.inl pc) i
  | output => exact load_runs old held ref (.inr pc) i
  | mark k => exact linear_runs (some (.mark k)) old ref pc i
  | compare k => exact linear_runs (some (.compare k)) old ref pc i
  | jump k =>
    exact jump_runs (.jcc32 4 (((0x405db1 : BitVec 64) - (k.jump + (6 : BitVec 64))).setWidth 32)) old ref pc
      (by cases k <;> decide +kernel) i
  | target k => exact linear_runs (some (.target k)) old ref pc i
  | stdoutSource => exact linear_runs (some .stdoutSource) old ref pc i
  | stderrSource => exact linear_runs (some .stderrSource) old ref pc i
  | call k =>
    apply call_runs (dest := 0x400180) (disp := k.disp) old ref pc _ _ _
      ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) k) _ i
    all_goals cases k <;> decide +kernel
  | wrapper d => exact linear_runs (some (.wrapper d)) old ref pc i
  | issue => exact issue_runs old ref (by rw [pc]; decide +kernel) i
  | ret => exact ret_runs old ref pc (by decide) (retText _ (.inr rfl)) i
  | testResult k => exact linear_runs (some (.testResult k)) old ref pc i
  | sign k =>
    exact jump_runs (.jcc32 8 (((0x405db1 : BitVec 64) - (k.signPc + (6 : BitVec 64))).setWidth 32)) old ref pc
      (by cases k <;> decide +kernel) i

private theorem service_ret_text (svc : ChildService) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 (svc.wrapper.sys + 2)) [0xc3], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (svc.wrapper.sys + 2 - 0x400000) 1
  all_goals cases svc <;> decide +kernel

theorem body_runs {s : KernelState} {tid p addr site} (found : postBody? addr = some site)
    (old : PathState s tid) (row : Holds rules tid p (.setup 3) s)
    (owner : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr) (i : StepInputs) : Runs s i := by
  have base : 0x401000 ≤ addr := by
    unfold postBody? at found
    split at found <;> cases found <;> decide
  have sp : s.regValue .rsp = 0x4479d0 := by
    have start := old.stack_at owner
    rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr base)] at start
    exact start
  have image := (old.storage.memory owner.task (TaskAt.lookup owner.toTaskAt)).1
  have access := body_access found sp (fun use => (old.regs.live owner).1 (pc ▸ use))
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody ProvableZdr.Gate.Proof.Sub.ChildExecPath.inside_read) old.storage.memory owner)
  obtain ⟨v,ran,_⟩ := post_body_step site row owner (user_execution_lookup owner) image i (old.cpu.ready owner i) pc access
  exact ⟨_,_,ran⟩

theorem wrapper_line_runs {s : KernelState} {tid addr site} (_found : wrapperLine? addr = some site)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr)
    (i : StepInputs) : Runs s i := by
  have loc := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  exact census_runs site.row old ref loc i (site.guard _ loc)

theorem post_call_runs {s : KernelState} {tid addr site} (found : postCall? addr = some site)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (i : StepInputs) : Runs s i := by
  apply call_runs (dest := site.entry) old ref pc _ _ site.target site.text site.allowed i
  all_goals unfold postCall? at found; split at found <;> cases found <;> decide +kernel

/-- Every row of the post-dup body and its wrappers. -/
theorem post_runs {s : KernelState} {tid p} (old : PathState s tid)
    (row : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (region : InRegion s tid postPcs postWrappers (live s)) (i : StepInputs) : Runs s i := by
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rcases region with ⟨_,atBody⟩ | ⟨w,wm,ret,member,word,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have cover := post_body_coverage _ atBody
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at cover
    rw [repr] at cover
    rcases cover with plain | call | branch
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp plain
      exact body_runs found old row ref rfl i
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact post_call_runs found old ref rfl i
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp branch
      apply jump_runs site.form old ref rfl site.checked i
  · obtain ⟨svc,kind,atW⟩ := wrapper_service .post wm
    rw [← atW] at pos
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with atIssue | atRet | line
    · have listed : svc.wrapper.sys ∈ setupSysPcs := by cases svc <;> first | decide +kernel | contradiction
      exact issue_runs old ref (atIssue ▸ listed) i
    · let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
      have pc : s.RIP = addr := BitVec.toNat_inj.mp (atRet.trans (by cases svc <;> rfl))
      exact ret_runs old ref pc (by cases svc <;> decide +kernel) (service_ret_text svc) i
    · obtain ⟨site,found,_⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_line_runs found old ref rfl i
  · cases bad

/-- A selected setup child at any of its rows takes a modeled step. -/
theorem setup_runs {s : KernelState} {tid p j} (old : PathState s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid) (i : StepInputs) :
    Runs s i := by
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,atRow,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_runs old held ref ⟨row,member,atRow⟩ i
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_runs old held ref region i

/-! ## The live setup child's path state

The walk induction of `LiveArchive` gives the path state at every setup row,
given three external facts, stated here explicitly. -/

/-- Failure arm of `ExecReplyFrame`: the reply to the setup
child's own execve that leaves the walk in setup either ends its user
execution or keeps its path state (a failed execve keeps the old space). -/
def ExecReplyPath : Prop := ∀ {h s w u d es tid p j n}, Invariant installed h s w → SourceFacts h s →
  tid ≠ pid1 → outstandingChild h = some tid → PathState s tid →
  Holds rules tid p (.setup j) s → Holds rules tid p (.setup n) u →
  ChildExecReply s u tid d es → Outside u tid ∨ PathState u tid

/-- From `ImageStep.outside` (`ImageStepFrame`): once the child
has no user-mode gate execution it never regains one. -/
def OutsideKept : Prop := ∀ {h s w u d es tid}, Invariant installed h s w → SourceFacts h s →
  tid ≠ pid1 → outstandingChild h = some tid → Engine.step P s d = .next u es →
  Outside s tid → Outside u tid

/-- Recover the path from the bytes of this birth and the source facts at each archived edge. -/
theorem live_setup_path_of_bytes {h s w tid j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1)
    (execReply : ExecReplyPath) (kept : OutsideKept)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (bytes : ChildBytes f.after tid) (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ PathState s tid := by
  obtain ⟨⟨v,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  obtain ⟨_,afterFork⟩ := Contracts.Reply.after_edge inv cut
  have fork := (last_segment (cut ▸ inv.reached)).1
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
    (base := pre ++ [f]) walk ?_ (fun _ x => Outside x tid ∨ PathState x tid)
    (.inr (PathState.born prior origin afterFork birth fork bytes))
  · intro hist w' v' k n e before facts after_ index held heldAfter ran change old
    rcases old with outside | path
    · exact .inl (kept before facts other index ran outside)
    · by_cases inside : Outside e.before tid
      · exact .inl (kept before facts other index ran inside)
      obtain ⟨s',d,u,es⟩ := e
      rcases path.step_or_execve before facts after_ other index inside held ran with next | exec
      · exact .inr next
      · exact execReply before facts other index path held heldAfter exec
  · intro xs x rest split
    have split' : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have index := live xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using index,Contracts.Reply.after_edge inv split'⟩

theorem live_setup_path {h s w tid j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWord 0x447a98 0x44e008) (config : ForkWord 0x44e018 pathAddress)
    (execReply : ExecReplyPath) (kept : OutsideKept)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ PathState s tid := by
  obtain ⟨⟨_, prior⟩, origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  exact live_setup_path_of_bytes inv src other execReply kept cut birth live
    (birth_bytes spill config prior origin birth (last_segment (cut ▸ inv.reached)).1) walk

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
