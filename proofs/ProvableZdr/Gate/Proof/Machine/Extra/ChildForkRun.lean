import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOperand
import ProvableZdr.Gate.Contracts.Launch.ChildBranch
import ProvableZdr.Gate.Proof.MachineProcsRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs

deriving instance DecidableEq for ArmRegs

def live (s : KernelState) : Resume := ⟨false,s.RIP.toNat,Machine.ThreadContext.capture s⟩

theorem resume_live {s : KernelState} {tid} (ref : KernelData.UserExecution s.external tid) :
    taskResume? s tid = some (live s) := by
  simp [live,taskResume?,TaskAt.lookup ref.toTaskAt,Procs.user_of_isUser ref.user,ref.selected,Machine.ThreadContext.capture]

/-- Select the measured row for a running child before the post-dup code. -/
theorem arm_source_of_resume {s : KernelState} {tid p j addr k regs}
    (held : Holds rules tid p (.setup j) s) (saved : taskResume? s tid = some (live s))
    (pc : s.RIP.toNat = addr)
    (uniqueRow : ∀ row ∈ armRows, row.1 = addr → row.2 = (k,regs))
    (outside : addr ∉ postPcs ∧ ∀ w ∈ postWrappers, addr ∉ w.pcs) :
    regs.holds s tid (Machine.ThreadContext.capture s) k j.val := by
  have pos := held.1.1 _ saved
  rcases pos with ⟨_,row,mem,atPc,atRegs⟩ | ⟨bad,_⟩ | ⟨_,post⟩
  · have eq := uniqueRow row mem (atPc.trans pc)
    simpa only [eq,live] using atRegs
  · cases bad
  · rcases post with ⟨_,mem⟩ | ⟨w,member,_,_,_,⟨_,mem⟩ | ⟨bad,_⟩⟩
    · exact (outside.1 (pc ▸ mem)).elim
    · exact (outside.2 w member (pc ▸ mem)).elim
    · cases bad

theorem arm_source {s : KernelState} {tid p j addr k regs}
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = addr)
    (uniqueRow : ∀ row ∈ armRows, row.1 = addr → row.2 = (k,regs))
    (outside : addr ∉ postPcs ∧ ∀ w ∈ postWrappers, addr ∉ w.pcs) :
    regs.holds s tid (Machine.ThreadContext.capture s) k j.val :=
  arm_source_of_resume held (resume_live ref) pc uniqueRow outside

theorem live_frame {s u : KernelState} {backing : BackingStore} {tid} (ref : KernelData.UserExecution s.external tid)
    (same : u.external = {s.external with backing := backing}) : taskResume? u tid = some (live u) := by
  have current : u.external.UserExecution tid := by
    rw [same]
    exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  exact resume_live current

theorem unblocked_frame {s u : KernelState} {backing : BackingStore} {tid p} (ref : KernelData.UserExecution s.external tid)
    (same : u.external = {s.external with backing := backing}) : BlockedAt u tid p := by
  have found : u.external.task? tid = some ref.task := by rw [same]; exact TaskAt.lookup ref.toTaskAt
  have phase : ref.task.phase = .user := Procs.user_of_isUser ref.user
  intro t en w lookup blocked
  cases Option.some.inj (found.symm.trans lookup)
  rw [phase] at blocked
  contradiction

theorem setup_frame {s u : KernelState} {backing : BackingStore} {tid p j}
    (old : SetupRow s tid p j) (ref : KernelData.UserExecution s.external tid) (same : u.external = {s.external with backing := backing})
    (route : ∀ r, taskResume? u tid = some r → ArmPosition u tid j.val r) : SetupRow u tid p j := by
  intro r hr
  obtain ⟨table,_,cwd,input,output,status,flag⟩ := old _ (resume_live ref)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [SetupTable,same,KernelData.task?,KernelData.fileTable?] using table
  · exact route r hr
  · simpa only [RootCwd,same,KernelData.task?,KernelData.fsContext?] using cwd
  · simpa only [descriptorFile?,same,KernelData.task?,KernelData.fileTable?] using input
  · simpa only [descriptorFile?,same,KernelData.task?,KernelData.fileTable?] using output
  · simpa only [descriptorFile?,same,KernelData.task?,KernelData.fileTable?] using status
  · simpa only [descriptorCloexec,same,KernelData.task?,KernelData.fileTable?] using flag

/-- Reassemble the setup row after a CPU instruction that preserved the
external state. The current user task supplies the only possible resume. -/
theorem arm_target {s u : KernelState} {backing : BackingStore} {tid p j}
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (same : u.external = {s.external with backing := backing}) (row : Nat × Nat × ArmRegs) (mem : row ∈ armRows)
    (pc : u.RIP.toNat = row.1) (regs : row.2.2.holds u tid (Machine.ThreadContext.capture u) row.2.1 j.val) :
    Holds rules tid p (.setup j) u := by
  have saved := live_frame ref same
  have pos : Position u tid p (.setup j) := by
    intro r hr
    cases Option.some.inj (saved.symm.trans hr)
    exact Or.inl ⟨rfl,row,mem,pc.symm,regs⟩
  exact ⟨⟨pos,fun _ => unblocked_frame ref same⟩,setup_frame held.2 ref same
    (fun r hr => (pos r hr).imp_right (fun other => other.imp_right Or.inl))⟩

/-- At the first measured child PC, fetch the RET from this task's image,
read the continuation from this task's stack and advance its setup row. -/
theorem fork_ret_step {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x400216) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4037aa ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  let g : ArmRegs := {rax0 := true,base := true,ret := some 0x4037aa}
  have row := arm_source (k := 0) (regs := g) held ref (congrArg BitVec.toNat pc)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨zero,_,_,_,base,_,_,_,ret,stage⟩ := row
  obtain ⟨rbx,input,output⟩ := base rfl
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) (0x4037aa : BitVec 64)
    (by decide) ref.selected (ret _ rfl)
  have code : CodeIn Img.code s := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have member : ∀ x ∈ codeRange 0x400216 [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x216 1
    all_goals decide +kernel
  obtain ⟨u,ran,rip,same,next,_,keep⟩ := gate_ret_frame ref i user ready pc
    (fun x hx => code x (member x hx)) (by decide) read saved (by decide)
  refine ⟨u,ran,rip,same,next,arm_target held ref same (0x4037aa,0,{rax0 := true,base := true})
    (by decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  have z : (u.regValue .rax).toNat = 0 := (congrArg BitVec.toNat (keep 0 (by decide))).trans (zero rfl)
  have b : (u.regValue .rbx).toNat = 0x44e040 := (congrArg BitVec.toNat (keep 3 (by decide))).trans rbx
  have stage0 : j.val = 0 := stage
  simp [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,
    X86.State.regValue] at z b ⊢
  exact ⟨z,⟨b,by simpa only [taskBytes,taskByte,same] using input,
    by simpa only [taskBytes,taskByte,same] using output⟩,Fin.ext stage0⟩

/-- The three instruction sites between the fork wrapper and the child arm. -/
inductive ForkBranch | test | sign | zero

def ForkBranch.source : ForkBranch → Nat × ArmRegs
  | .test => (0x4037aa,{rax0 := true,base := true})
  | .sign => (0x4037ad,{rax0 := true,zf := some true,sf := some false,base := true})
  | .zero => (0x4037b3,{zf := some true,base := true})

def ForkBranch.target : ForkBranch → Nat × ArmRegs
  | .test => ForkBranch.sign.source
  | .sign => ForkBranch.zero.source
  | .zero => (0x404444,{base := true})

/-- Each fork branch advances one accepted edge, preserves the child's
physical descriptors and carries the session words into the next row. -/
theorem fork_branch_step (site : ForkBranch) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = site.source.1) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP.toNat = site.target.1 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := 0) (regs := site.source.2) held ref pc
    (by cases site <;> decide +kernel) (by cases site <;> decide +kernel)
  obtain ⟨zero,zf,sf,_,base,_,_,_,_,stage⟩ := row
  have stage0 : j = 0 := Fin.ext (by cases site <;> exact stage)
  obtain ⟨rbx,input,output⟩ := base (by cases site <;> rfl)
  have keepBase {u : KernelState} (same : u.external = s.external) (bx : u.regValue .rbx = s.regValue .rbx) :
      (u.regValue .rbx).toNat = 0x44e040 ∧ taskBytes u tid 0x451080 (leBytes 4 2) ∧
        taskBytes u tid 0x45108c (leBytes 4 5) :=
    ⟨(congrArg BitVec.toNat bx).trans rbx,by simpa only [taskBytes,taskByte,same] using input,
      by simpa only [taskBytes,taskByte,same] using output⟩
  have code : CodeIn Img.code s := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have result {u : KernelState} (ran : Engine.step P s (.run i) = .next u [])
      (rip : u.RIP.toNat = site.target.1) (same : u.external = s.external)
      (next : ReadyToStepAt i.tsc i.pageFaultPresent u)
      (regs : site.target.2.holds u tid (Machine.ThreadContext.capture u) 0 j.val) :
      Engine.step P s (.run i) = .next u [] ∧ u.RIP.toNat = site.target.1 ∧ u.external = s.external ∧
        ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u :=
    And.intro ran ⟨rip,same,next,arm_target held ref same (site.target.1,0,site.target.2)
      (by cases site <;> decide +kernel) rip regs⟩
  cases site with
  | test =>
    have z : s.regValue .rax = 0 := BitVec.toNat_inj.mp (zero rfl)
    obtain ⟨u,ran,rip,same,next,sign,eq,keep⟩ := fork_test_frame ref user code (BitVec.toNat_inj.mp pc) z i ready
    refine ⟨u,result ran (congrArg BitVec.toNat rip) same next ?_⟩
    have az : (u.regValue .rax).toNat = 0 := congrArg BitVec.toNat ((keep 0).trans z)
    simpa [ForkBranch.target,ForkBranch.source,ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,
      X86.State.regValue] using And.intro az (And.intro eq (And.intro sign (And.intro (keepBase same (keep 3)) stage0)))
  | sign =>
    obtain ⟨u,ran,rip,same,next,flags,keep⟩ := fork_sign_frame ref user code (BitVec.toNat_inj.mp pc) (sf _ rfl) i ready
    refine ⟨u,result ran (congrArg BitVec.toNat rip) same next ?_⟩
    have eq := flags.trans (zf _ rfl)
    simpa [ForkBranch.target,ForkBranch.source,ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,
      X86.State.regValue] using And.intro eq (And.intro (keepBase same (keep 3)) stage0)
  | zero =>
    obtain ⟨u,ran,rip,same,next,keep⟩ := fork_zero_frame ref user code (BitVec.toNat_inj.mp pc) (zf _ rfl) i ready
    refine ⟨u,result ran (congrArg BitVec.toNat rip) same next ?_⟩
    simpa [ForkBranch.target,ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,
      X86.State.regValue] using And.intro (keepBase same (keep 3)) stage0

end ProvableZdr.Gate.Proof.Extra.ChildTrack
