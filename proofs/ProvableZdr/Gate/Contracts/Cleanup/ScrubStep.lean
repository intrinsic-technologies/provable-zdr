import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Memory.Location
import X86Proofs.Lift.Generated.Footprints.Stos
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

/-- Read back a byte after writing a uniform fill. An older byte with that
value stays equal to it even if both virtual addresses map to one backing cell. -/
theorem fill_read {space : AddressSpace} {backing : BackingStore}
    {dst addr : Nat} {fill old : UInt8}
    (read : space.readByte? backing .read addr = some old)
    (same : dst = addr ∨ old = fill) :
    space.readByte? (Memory.writeByte space backing dst fill) .read addr = some fill := by
  cases mapped : space.resolve addr with
  | none => simp [AddressSpace.readByte?, mapped] at read
  | some info =>
    obtain ⟨m,page,off⟩ := info
    have loc : Memory.location space addr = some (page,off) := by simp [Memory.location, mapped]
    have valid := Memory.location_offset _ _ _ _ loc
    by_cases allow : m.permissions.allows .read = true
    · simp [AddressSpace.readByte?, mapped, allow] at read ⊢
      rcases same with rfl | rfl
      · simp [Memory.writeByte, loc, Memory.read_write _ _ _ _ _ _ valid valid]
      · cases written : Memory.location space dst with
        | none => simpa [Memory.writeByte, written] using read
        | some target =>
          obtain ⟨p,o⟩ := target
          simp [Memory.writeByte, written, Memory.read_write _ _ _ _ _ _
            (Memory.location_offset _ _ _ _ written) valid, read]
    · simp [AddressSpace.readByte?, mapped, allow] at read

/-- A one-byte observation includes the same user-address and read-permission
checks that the frozen trace applies when PID 1 is parked. -/
private theorem memory_one {s : KernelState} {task : Task} {space : AddressSpace} {addr : Nat} {v : UInt8}
    (found : s.external.task? pid1 = some task) (mapped : s.external.space? task.space = some space) :
    memory s pid1 addr 1 = some (octets [v]) ↔
      AddressSpace.isUserAddress addr = true ∧ space.readByte? s.external.backing .read addr = some v := by
  cases low : AddressSpace.isUserAddress addr <;> cases byte : space.readByte? s.external.backing .read addr <;>
    simp [memory, found, mapped, AddressSpace.readPrefix, low, byte, octets, guard, pure, bind, Option.bind]

/-- At positive RCX the exact model step exposes the processor readiness,
repeat flag, register frame and memory writes of REP STOSB. -/
theorem pid1_stosb_effect {s : KernelState} {inputs : StepInputs}
    {ref : KernelData.UserExecution s.external pid1}
    (execution : s.external.userExecution? pid1 = some ref)
    (ready : ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s)
    (code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s)
    (pre : ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s inputs.bits))
    (positive : rcx.read s ≠ 0) :
    let t := attemptState s inputs.bits
    let effect := repStosIterEffect 8 s.RIP 2 t
    ∃ u, Engine.step P s (.run inputs) = .next u [] ∧ ReadyMidRepAt inputs.tsc inputs.pageFaultPresent u ∧
      u.Repeat_String_Operation = repIterFlag s ∧ effect.Holds (clearRep s) (clearRep u) ∧
      u.external = (applyWrites s effect.writes).external := by
  dsimp only
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre s.RIP 1)
    (fun stride => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data s.RIP)
      (rep_stosb_iter_effect_step_data stride s.RIP) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre s.RIP 1)
    (fun stride => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data s.RIP)
      (rep_stosb_iter_effect_exact_data stride s.RIP) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  obtain ⟨fetch,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3,0xaa] (by decide) fetch low
  obtain ⟨u, ran, next, flag, holds, result⟩ := engineStep_of_stepEffectRep s pid1 ref inputs execution ready
    eff exactStep code pre free
  have ne : rcx.read (attemptState s inputs.bits) ≠ 0 := positive
  simp only [repStosStepEffect, ne, ↓reduceIte] at holds result
  have nonzero : (rcx.read (attemptState s inputs.bits) == 0) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => ne (eq_of_beq h)
  simp only [repStepFlag,nonzero,Bool.not_false,Bool.true_and] at flag
  exact ⟨u,ran,next,flag,holds,result⟩

/-- One accepted REP STOSB iteration, using the gate's guard and literal
opcode. The only change to kernel data is writing the byte at RDI. -/
theorem pid1_stosb_step {s : KernelState} {inputs : StepInputs}
    {ref : KernelData.UserExecution s.external pid1}
    (execution : s.external.userExecution? pid1 = some ref)
    (ready : ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s)
    (code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s)
    (pre : ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s inputs.bits))
    (positive : rcx.read s ≠ 0) :
    ∃ u, Engine.step P s (.run inputs) = .next u [] ∧
    u.RIP = (if rcx.read s - 1 = 0 then s.RIP + 2 else s.RIP) ∧
    rdi.read u = rdi.read s + 1 ∧ rcx.read u = rcx.read s - 1 ∧
    (Operand.reg 0 : Operand 8).read u = (Operand.reg 0 : Operand 8).read s ∧
    u.RFLAGS.DF = s.RFLAGS.DF ∧
    (∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? (rdi.read s).toNat = some m ∧ m.pagePermissions.write = true) ∧
    u.external = Machine.Platform.writeByte s.external (rdi.read s).toNat
      (UInt8.ofNat ((Operand.reg 0 : Operand 8).read s).toNat) := by
  obtain ⟨u,ran,_,_,holds,result⟩ := pid1_stosb_effect execution ready code pre positive
  have al := holds.agrees.read (n := 8) (r := 0) (by simp [repStosIterEffect_components])
  have direction : u.RFLAGS.DF = s.RFLAGS.DF := holds.agrees.df (by simp [repStosIterEffect_components])
  have access : Accessible .Memory_Write s.external (rdi.read s) 1 := by
    letI : X86.Machine.Bindings := Platform.Profile.bindings 0
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := false)⟩
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
    letI := memoryModel 0 false
    letI := dataModel 0 false
    rcases pre 0 false with zero | iter
    · exact (positive zero.rcxZero).elim
    · exact iter.write.mem
  obtain ⟨m, atAddr, write⟩ := access 0 (by decide)
  refine ⟨u,ran,holds.rip,holds.writes.1,holds.writes.2.1,al,direction,⟨m,by simpa using atAddr,write⟩,?_⟩
  rw [result]
  simp only [repStosIterEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk, Operand.write]
  simp [memStore, List.range_succ, attemptState]
  apply congrArg (fun x : BitVec 64 => Machine.Platform.writeByte s.external x.toNat _)
  exact BitVec.add_zero _

/-- Writing a byte onto the end of a uniform prefix extends it in PID 1's
address space, including when different addresses share backing. -/
theorem pid1_fill_prefix {s u : KernelState} (ref : KernelData.UserExecution s.external pid1)
    {base count : Nat} {fill old : UInt8}
    (filled : ∀ i < count, memory s pid1 (base + i) 1 = some (octets [fill]))
    (readable : memory s pid1 (base + count) 1 = some (octets [old]))
    (stored : u.external = Machine.Platform.writeByte s.external (base + count) fill) :
    ∀ i < count + 1, memory u pid1 (base + i) 1 = some (octets [fill]) := by
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have space : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have selected : LinuxUserProofs.Memory.space s.external = ref.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, task, space]
  rw [Memory.writeByte_eq, selected] at stored
  have nextTask : u.external.task? pid1 = some ref.task := by rw [stored]; exact task
  have nextSpace : u.external.space? ref.task.space = some ref.space := by rw [stored]; exact space
  intro i hi
  apply (memory_one nextTask nextSpace).mpr
  rw [stored]
  by_cases earlier : i < count
  · obtain ⟨user, rd⟩ := (memory_one task space).mp (filled i earlier)
    exact ⟨user, fill_read rd (.inr rfl)⟩
  · have eq : i = count := by omega
    subst i
    obtain ⟨user, rd⟩ := (memory_one task space).mp readable
    exact ⟨user, fill_read rd (.inl rfl)⟩

end ProvableZdr.Gate.Proof.Cleanup
