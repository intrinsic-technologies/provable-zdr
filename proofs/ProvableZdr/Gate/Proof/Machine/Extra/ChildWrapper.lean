import ProvableZdr.Gate.Proof.Machine.Extra.ChildWord
import ProvableZdr.Gate.Census.Rows.F400180

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.UserProcess X86Proofs Census CallSetup

/-- Use the located census models through the same selected-child runner. -/
def locatedSite (r : GateEffectSite) : FastEffectSite :=
  FastEffectSite.ofLocated r.pc r.bytes r.loc r.model r.exactModel r.placed r.text
    r.short r.free r.range r.guard

inductive DupInstruction | clearRdx | clearR10 | clearR8 | clearR9 | number deriving DecidableEq

noncomputable def DupInstruction.row : DupInstruction → FastEffectSite
  | .clearRdx => locatedSite F400180.row400180
  | .clearR10 => locatedSite F400180.row400182
  | .clearR8 => locatedSite F400180.row400185
  | .clearR9 => locatedSite F400180.row400188
  | .number => locatedSite F400180.row40018b

def DupInstruction.next : DupInstruction → BitVec 64
  | .clearRdx => 0x400182 | .clearR10 => 0x400185 | .clearR8 => 0x400188
  | .clearR9 => 0x40018b | .number => 0x400190

/-- The six wrapper PCs are shared by three calls. The descriptor stage in
the matching row identifies which saved continuation and arguments to keep. -/
private theorem dup_source {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) {addr} (pc : s.RIP.toNat = addr)
    (isWrapper : addr ∈ dup2WrapperPcs) :
    j.val < 3 ∧ (dup2Regs j.val).holds s tid (Machine.ThreadContext.capture s) j.val j.val := by
  have pos := held.1.1 _ (resume_live ref)
  have only : ∀ row ∈ armRows, row.1 ∈ dup2WrapperPcs →
      row.2.1 < 3 ∧ row.2.2 = dup2Regs row.2.1 := by decide +kernel
  have disjoint : ∀ a ∈ dup2WrapperPcs, a ∉ postPcs ∧ ∀ w ∈ postWrappers, a ∉ w.pcs := by decide +kernel
  rcases pos with ⟨_,row,mem,atPc,regs⟩ | ⟨bad,_⟩ | ⟨_,post⟩
  · have id := atPc.trans pc
    obtain ⟨small,eq⟩ := only row mem (id ▸ isWrapper)
    rw [eq] at regs
    have stage : j.val = row.2.1 := regs.2.2.2.2.2.2.2.2.2
    exact ⟨stage ▸ small,by simpa only [stage,live] using regs⟩
  · cases bad
  · rcases post with ⟨_,mem⟩ | ⟨w,hw,_,_,_,⟨_,mem⟩ | ⟨bad,_⟩⟩
    · exact ((disjoint addr isWrapper).1 (pc ▸ mem)).elim
    · exact ((disjoint addr isWrapper).2 w hw (pc ▸ mem)).elim
    · cases bad

/-- The last wrapper instruction sets RAX. Keep it while SYSCALL is
ready or pending, including across a park. The returning RET has the result. -/
def DupNumber (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r →
    ((r.pending = false ∧ r.pc = 0x400190) ∨ (r.pending = true ∧ r.pc = 0x400192)) →
    (r.ctx.get .rax).toNat = 33

/-- All five ordinary instructions in each of the three dup2 calls. They
preserve the arguments, R14 and the saved return address. The last sets RAX to 33. -/
theorem dup_wrapper_step (site : DupInstruction) {s : KernelState} {tid p j}
    (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = site.row.pc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = site.next ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u ∧
      DupNumber u tid := by
  obtain ⟨small,source⟩ := dup_source held ref (congrArg BitVec.toNat pc) (by cases site <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run site.row ref user image i ready pc (by cases site <;> exact pc)
  have rip : u.RIP = site.next := by cases site <;> exact holds.rip
  have same : u.external = s.external := by cases site <;> exact frame
  have keep (r : BitVec 5) (needed : r ∈ ([4,6,7,14] : List (BitVec 5))) :
      u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
    apply holds.agrees.agree (.reg r) _ rfl
    have components : (site.row.effect (attemptState s i.bits)).components =
        (site.row.effect (default : KernelState)).components := by cases site <;> rfl
    rw [components]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at needed
    rcases needed with rfl | rfl | rfl | rfl <;> cases site <;> decide +kernel
  obtain ⟨_,_,_,_,_,rdi,rsi,r14,ret,_⟩ := source
  have src : (u.regValue .rdi).toNat = dup2Src j.val := (congrArg BitVec.toNat (keep 7 (by decide))).trans (rdi _ rfl)
  have dst : (u.regValue .rsi).toNat = j.val := (congrArg BitVec.toNat (keep 6 (by decide))).trans (rsi _ rfl)
  have out : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14 (by decide))).trans (r14 rfl)
  have sp : u.regValue .rsp = s.regValue .rsp := keep 4 (by decide)
  have word : taskBytes u tid (u.regValue .rsp).toNat (leBytes 8 (dup2Ret j.val)) := by
    rw [sp]
    have saved : taskBytes s tid (s.regValue .rsp).toNat (leBytes 8 (dup2Ret j.val)) := ret _ rfl
    simpa only [taskBytes,taskByte,same] using saved
  have occurs : ∀ k : Fin 3, (site.next.toNat,k.val,dup2Regs k.val) ∈ armRows := by cases site <;> decide +kernel
  refine ⟨u,ran,rip,same,next,arm_target held ref same (site.next.toNat,j.val,dup2Regs j.val)
    (occurs ⟨_,small⟩) (congrArg BitVec.toNat rip) ?_,?_⟩
  · simpa [dup2Regs,ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,X86.State.regValue]
      using And.intro src (And.intro dst (And.intro out word))
  · intro r hr siteAt
    cases Option.some.inj ((live_frame ref same).symm.trans hr)
    rcases siteAt with ⟨_,atSys⟩ | ⟨bad,_⟩
    · change u.RIP.toNat = 0x400190 at atSys
      rw [rip] at atSys
      have last : ∀ a : DupInstruction, a.next.toNat = 0x400190 → a = .number := by
        intro a; cases a <;> decide +kernel
      cases last site atSys
      exact congrArg BitVec.toNat (show u.regValue .rax = 33 from holds.writes)
    · cases bad

/-- Issuing the wrapper's SYSCALL installs the actual saved entry and
preserves the pre-exec descriptor table and fork channels. -/
theorem dup_wrapper_issue {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (number : DupNumber s tid) (ref : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s) (pc : s.RIP = 0x400190) :
    let u := Syscall.pending s tid ref.task i.bits
    Engine.step P s (.run i) = .next u [] ∧ Holds rules tid p (.setup j) u ∧ DupNumber u tid := by
  let u := Syscall.pending s tid ref.task i.bits
  let entry := Syscall.entryOf (attemptState s i.bits)
  let updated := {ref.task with phase := Task.Phase.syscall entry}
  have found := TaskAt.lookup ref.toTaskAt
  have previous : s.external.task? tid = some ref.task := found
  have installed : u.external.task? tid = some updated := by simp [u,updated,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
  have ip : entry.returnPoint.rip = 0x400192 := by
    unfold entry
    rw [Syscall.entryOf_returnPoint]
    change s.RIP + 2 = _
    rw [pc]
    rfl
  have code : CodeIn Img.code s := VM.codeIn_of_space ref.selected found rfl image
  have member : ∀ x ∈ codeRange 0x400190 [0x0f,0x05], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x190 2
    all_goals decide +kernel
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := by rw [pc]; exact fun x hx => code x (member x hx)
  obtain ⟨atCode,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  refine ⟨Syscall.engineStep_syscall s tid ref.task i ref.selected previous (Procs.user_of_isUser ref.user)
    ref.spacePresent ready setup.lstar setup.sce atCode low,?_⟩
  have source := held.2 _ (resume_live ref)
  obtain ⟨small,g⟩ := dup_source held ref (congrArg BitVec.toNat pc) (by decide +kernel)
  obtain ⟨_,_,_,_,_,rdi,rsi,r14,ret,_⟩ := g
  have registers (r : X86.Syntax.Reg) (ne1 : r.fin.val ≠ 1)
      (ne11 : r.fin.val ≠ 11) : entry.context.get r = s.regValue r := by
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by exact ne11.symm), Vector.getElem_set_ne _ _ (by exact ne1.symm)]
  have keptByte (addr : Nat) : taskByte u tid addr = taskByte s tid addr := by
    simp only [taskByte,previous,installed,Option.bind_eq_bind,Option.bind_some]
    rfl
  have args : (dup2Regs j.val).holds u tid entry.context j.val j.val := by
    have sp : entry.context.get .rsp = s.regValue .rsp := registers _ (by decide) (by decide)
    have inp := (congrArg BitVec.toNat (registers .rdi (by decide) (by decide))).trans (rdi _ rfl)
    have dst := (congrArg BitVec.toNat (registers .rsi (by decide) (by decide))).trans (rsi _ rfl)
    have out := (congrArg BitVec.toNat (registers .r14 (by decide) (by decide))).trans (r14 rfl)
    have word : taskBytes s tid (s.regValue .rsp).toNat (leBytes 8 (dup2Ret j.val)) := ret _ rfl
    simpa [dup2Regs,ArmRegs.holds,sp,taskBytes,keptByte] using And.intro inp (And.intro dst (And.intro out word))
  have saved : taskResume? u tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by
    simp [taskResume?,installed,updated]
  have pos : Position u tid p (.setup j) := by
    intro r hr
    cases Option.some.inj (saved.symm.trans hr)
    exact .inr (.inl ⟨rfl,j.val,small,congrArg BitVec.toNat ip,args⟩)
  refine ⟨⟨⟨pos,?_⟩,?_⟩,?_⟩
  · intro _ t e w ht ph
    cases Option.some.inj (installed.symm.trans ht)
    change Task.Phase.syscall entry = .blocked e w at ph
    cases ph
  · intro r hr
    obtain ⟨table,_,cwd,input,output,status,flag⟩ := source
    obtain ⟨t,tab,fi,fo,a,b,fin,fout,ht,lookups⟩ := table
    cases Option.some.inj (previous.symm.trans ht)
    have sameFiles (n : Nat) : descriptorFile? u tid n = descriptorFile? s tid n := by
      simp only [descriptorFile?,installed,previous,Option.bind_eq_bind,Option.bind_some]
      rfl
    have sameFlag (n : Nat) : descriptorCloexec u tid n = descriptorCloexec s tid n := by
      simp only [descriptorCloexec,installed,previous,Option.bind_eq_bind,Option.bind_some]
      rfl
    refine ⟨⟨updated,tab,fi,fo,a,b,fin,fout,installed,lookups⟩,
      (pos r hr).imp_right (fun x => x.imp_right Or.inl),?_,
      (sameFiles _).trans input,(sameFiles _).trans output,(sameFiles _).trans status,(sameFlag _).trans flag⟩
    obtain ⟨t,fs,ht,hfs,root⟩ := cwd
    cases Option.some.inj (previous.symm.trans ht)
    exact ⟨updated,fs,installed,hfs,root⟩
  · intro r hr _
    cases Option.some.inj (saved.symm.trans hr)
    exact (congrArg BitVec.toNat (registers .rax (by decide) (by decide))).trans
      (number _ (resume_live ref) (.inl ⟨rfl,congrArg BitVec.toNat pc⟩))

theorem dup_ret_registers {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = 0x400192) :
    ∃ k < 3, (ArmRegs.holds {r14 := true,ret := some (dup2Ret k),result := true}
      s tid (Machine.ThreadContext.capture s) k j.val) := by
  have pos := held.1.1 _ (resume_live ref)
  rcases pos with ⟨_,row,mem,atPc,regs⟩ | ⟨bad,_⟩ | ⟨_,post⟩
  · have only : ∀ r ∈ armRows, r.1 = 0x400192 → r.2.1 < 3 ∧
        r.2.2 = {r14 := true,ret := some (dup2Ret r.2.1),result := true} := by decide +kernel
    obtain ⟨small,eq⟩ := only row mem (atPc.trans (congrArg BitVec.toNat pc))
    exact ⟨_,small,by simpa only [← eq,live] using regs⟩
  · cases bad
  · have outside : 0x400192 ∉ postPcs ∧ ∀ w ∈ postWrappers, 0x400192 ∉ w.pcs := by decide +kernel
    rcases post with ⟨_,mem⟩ | ⟨w,hw,_,_,_,⟨_,mem⟩ | ⟨bad,_⟩⟩
    · change s.RIP.toNat ∈ postPcs at mem
      rw [pc] at mem
      exact (outside.1 mem).elim
    · change s.RIP.toNat ∈ w.pcs at mem
      rw [pc] at mem
      exact (outside.2 w hw mem).elim
    · cases bad

/-- The returning wrapper uses the continuation saved by this particular
call. Both the error and success keep the descriptor stage established at reply. -/
theorem dup_wrapper_ret {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x400192) :
    ∃ k < 3, ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP.toNat = dup2Ret k ∧
      u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  obtain ⟨k,small,regs⟩ := dup_ret_registers held ref pc
  obtain ⟨_,_,_,_,_,_,_,out,ret,stage⟩ := regs
  let target := BitVec.ofNat 64 (dup2Ret k)
  have val : target.toNat = dup2Ret k := by unfold target dup2Ret; split <;> first | rfl | (split <;> rfl)
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by rw [val]; unfold dup2Ret; split <;> first | decide | (split <;> decide)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [val]; exact ret _ rfl)
  have imageCode : CodeIn Img.code s := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have member : ∀ x ∈ codeRange 0x400192 [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x192 1
    all_goals decide +kernel
  obtain ⟨u,ran,rip,same,next,_,keep⟩ := gate_ret_frame ref i user ready pc (fun x hx => imageCode x (member x hx))
    (by decide) read saved low
  have atRet := (congrArg BitVec.toNat rip).trans val
  have occurs : ∀ idx : Fin 3, (dup2Ret idx.val,idx.val,{r14 := true,result := true}) ∈ armRows := by decide +kernel
  refine ⟨k,small,u,ran,atRet,same,next,arm_target held ref same (dup2Ret k,k,{r14 := true,result := true})
    (occurs ⟨_,small⟩) atRet ?_⟩
  have r14 : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14 (by decide))).trans (out rfl)
  have rax : u.regValue .rax = s.regValue .rax := keep 0 (by decide)
  simp [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get]
  refine ⟨r14,?_,?_⟩
  · change (u.regValue .rax).msb = false → _
    rw [rax]; exact stage.1
  · change (u.regValue .rax).msb = true → _
    rw [rax]; exact stage.2

end ProvableZdr.Gate.Proof.Extra.ChildTrack
