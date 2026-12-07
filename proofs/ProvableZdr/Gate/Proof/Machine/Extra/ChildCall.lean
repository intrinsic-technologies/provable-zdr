import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

/-- The three measured calls to the dup2 wrapper. -/
inductive DupCall | input | stdout | stderr

def DupCall.k : DupCall → Nat | .input => 0 | .stdout => 1 | .stderr => 2
def DupCall.pc : DupCall → BitVec 64 | .input => 0x404467 | .stdout => 0x40448a | .stderr => 0x4044ad
def DupCall.disp (site : DupCall) : BitVec 32 := ((0x400180 : BitVec 64) - (site.pc + 5)).setWidth 32

private theorem text (site : DupCall) : ∀ x ∈ codeRange site.pc (encodeCallRel32 site.disp), x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (site.pc.toNat - 0x400000) 5
  all_goals cases site <;> decide +kernel

/-- The physical stack push and the saved child register file of a measured
direct CALL. The continuation can be read back through this child's space. -/
theorem child_call_rel32 {s : KernelState} {tid} {addr : BitVec 64} {disp : BitVec 32}
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (allowed : refusalFree (encodeCallRel32 disp) = true)
    (targetLow : (branchTarget addr 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = branchTarget addr 5 (disp.signExtend 64) ∧
      stackPtr u = pushAddr s ∧ u.external = memStore s.external (pushAddr s) (addr + (5 : BitVec 64)) ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      taskBytes u tid (stackPtr u).toNat (leBytes 8 (addr + (5 : BitVec 64)).toNat) ∧
      ∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  have img := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have code : CodeIn (codeRange addr (encodeCallRel32 disp)) s := fun x hx => img x (text x hx)
  obtain ⟨encoded,short⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP (encodeCallRel32 disp)) s from pc ▸ code)
    (by simp [encodeCallRel32]) (by simp [encodeCallRel32,immBytes])
  have free := refusal_of_codeAt s (encodeCallRel32 disp) allowed encoded short
  have addrLow : (pushAddr s).toNat + 8 ≤ LinuxUserProofs.Memory.userLimit := by
    unfold AddressSpace.userAddressLimit BackingStore.pageSize at low
    unfold LinuxUserProofs.Memory.userLimit
    omega
  have pre := (forAllInputs_dataStorePre (addr := pushAddr) (len := 8) (s := attemptState s i.bits) pc).mpr
    ⟨addrLow,writable⟩
  obtain ⟨u,ran,next,holds,writes⟩ := engineStep_of_stepExact s tid ref i user ready
    (StepEffectAt.of_models (fun eq => call_rel32_effect_step_data addr disp (eq ▸ targetLow)) _ _)
    (StepExactAt.of_models (fun eq => call_rel32_effect_exact_data addr disp (eq ▸ targetLow)) _ _) code pre free
  have sp : stackPtr u = pushAddr s := holds.writes.1
  have updated : u.external = memStore s.external (pushAddr s) (addr + (5 : BitVec 64)) := by
    change u.external = (applyWrites s (pushEffect (fun _ => branchTarget addr 5 (disp.signExtend 64))
      (fun _ => addr + (5 : BitVec 64)) s).writes).external at writes
    exact writes.trans (applyWrites_pushEffect_external_on _ _ s)
  obtain ⟨b,backing⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have same := updated.trans backing
  have current : u.external.UserExecution tid := by rw [same]; exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  have readable : Readable u.external (pushAddr s) 8 := by
    refine ⟨addrLow,fun n hn => ?_⟩
    obtain ⟨m,mapped,w⟩ := writable n hn
    refine ⟨m,?_,?_⟩
    · rw [same]; exact mapped
    · change m.pagePermissions.write = true at w
      simp [Machine.Platform.access,AddressSpace.Permissions.allows,w]
  have value : memLoad u.external (pushAddr s) 64 = addr + (5 : BitVec 64) := holds.writes.2
  have bytes := taskBytes_of_operand (n := 8) current (addr + (5 : BitVec 64)) low readable value
  have keep (r : BitVec 5) (apart : r ≠ 4) : u.GPR[(gprIndex r).val]'(gprIndex r).isLt = s.GPR[(gprIndex r).val]'(gprIndex r).isLt :=
    holds.agrees.agree (.reg r) (by simp only [callEffect,pushEffect_components,List.mem_cons,Component.reg.injEq,reduceCtorEq,List.not_mem_nil,or_false]; exact apart) rfl
  exact ⟨u,ran,holds.rip,sp,updated,next,by rwa [sp],keep⟩

/-- A CALL to the shared wrapper pushes this site's own return word.
Read the finished physical store back through the new task's address space. -/
theorem dup_call_step (site : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = site.pc)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400180 ∧ stackPtr u = pushAddr s ∧
      u.external = memStore s.external (pushAddr s) (site.pc + (5 : BitVec 64)) ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  let g : ArmRegs := {r14 := true,rdi := some (dup2Src site.k),rsi := some site.k}
  have source := arm_source (k := site.k) (regs := g) held ref (congrArg BitVec.toNat pc)
    (by cases site <;> decide +kernel) (by cases site <;> decide +kernel)
  have dest : branchTarget site.pc 5 (site.disp.signExtend 64) = 0x400180 := by cases site <;> decide +kernel
  obtain ⟨u,ran,hit,sp,updated,next,bytes,keep⟩ := child_call_rel32 ref user image i ready pc (text site)
    (by cases site <;> decide +kernel) (by rw [dest]; decide) low writable
  obtain ⟨b,backing⟩ := memStore_kernel_eq s.external (pushAddr s) (site.pc + (5 : BitVec 64))
  have same := updated.trans backing
  have cont : (site.pc + (5 : BitVec 64)).toNat = dup2Ret site.k := by cases site <;> decide +kernel
  rw [cont] at bytes
  obtain ⟨_,_,_,_,_,di,si,r14,_,idx⟩ := source
  have src : (u.regValue .rdi).toNat = dup2Src site.k := (congrArg BitVec.toNat (keep 7 (by decide))).trans (di _ rfl)
  have dst : (u.regValue .rsi).toNat = site.k := (congrArg BitVec.toNat (keep 6 (by decide))).trans (si _ rfl)
  have out : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14 (by decide))).trans (r14 rfl)
  have word : taskBytes u tid (u.regValue .rsp).toNat (leBytes 8 (dup2Ret site.k)) := by
    change taskBytes u tid (stackPtr u).toNat _
    exact bytes
  have stage : j.val = site.k := idx
  have rip := hit.trans dest
  refine ⟨u,ran,rip,sp,updated,next,arm_target held ref same (0x400180,site.k,dup2Regs site.k)
    (by cases site <;> decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  simpa [dup2Regs,ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,X86.State.regValue]
    using And.intro src (And.intro dst (And.intro out (And.intro word stage)))

end ProvableZdr.Gate.Proof.Extra.ChildTrack
