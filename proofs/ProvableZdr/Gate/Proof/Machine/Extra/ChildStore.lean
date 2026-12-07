import ProvableZdr.Gate.Proof.Machine.Extra.ChildWord

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs Census

/-- A single physical store leaves a checked task byte at a different page
offset unchanged, including when the two mappings alias a backing page. -/
theorem taskByte_store_apart {s u : KernelState} {tid a b value}
    (store : u.external = Machine.Platform.writeByte s.external a value)
    (apart : a % BackingStore.pageSize ≠ b % BackingStore.pageSize) :
    taskByte u tid b = taskByte s tid b := by
  rw [LinuxUserProofs.Memory.writeByte_eq] at store
  have tasks (id : Tid) : u.external.task? id = s.external.task? id := by rw [store]; rfl
  have spaces (id : AddressSpaceId) : u.external.space? id = s.external.space? id := by rw [store]; rfl
  cases task : s.external.task? tid with
  | none => simp [taskByte,tasks,task]
  | some t =>
    cases space : s.external.space? t.space with
    | none => simp [taskByte,tasks,task,spaces,space]
    | some peer =>
      by_cases low : AddressSpace.isUserAddress b = true
      · have found : u.external.task? tid = some t := by rw [store]; exact task
        have lookup : u.external.space? t.space = some peer := by rw [store]; exact space
        have eq := LinuxUserProofs.Memory.byte_writeByte_of_separate
          (LinuxUserProofs.Memory.space s.external) peer s.external.backing a value b
          (fun cell l r => apart ((LinuxUserProofs.Memory.location_offset_eq _ _ _ l).symm.trans
            (LinuxUserProofs.Memory.location_offset_eq _ _ _ r)))
        simp only [taskByte,found,lookup,task,space,Option.bind_eq_bind,Option.bind_some,low,↓reduceIte]
        rw [store]
        cases loc : peer.resolve b with
        | none => simp [AddressSpace.readByte?,loc]
        | some cell =>
          obtain ⟨mapping,page,offset⟩ := cell
          simp only [LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,loc,Option.map_some] at eq
          simp [AddressSpace.readByte?,loc,eq]
      · simp [taskByte,store,low]

/-- The measured byte store at 0x404444 changes only the backing byte at
0x44e000. Its guard is write access in the selected child's address space. -/
theorem fork_flag_store {s : KernelState} {tid}
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x404444)
    (access : Accessible .Memory_Write s.external 0x44e000 1) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x40444b ∧
      u.external = Machine.Platform.writeByte s.external 0x44e000 1 ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  let am := AddrMode.rip (Img.place_f_4011a0.rel32 Img.Fn.f_4011a0.code 63)
  have addr : storeAddrAt 0x404444 am (3 + am.tail.length) (attemptState s i.bits) = 0x44e000 := by
    change (0x40444b : BitVec 64) + _ = _
    decide +kernel
  have guard : F4011a0P13.row404444.pre (attemptState s i.bits) := by
    apply (forAllInputs_dataStorePre (s := attemptState s i.bits) pc).mpr
    change (storeAddrAt 0x404444 am _ (attemptState s i.bits)).toNat + 1 ≤ _ ∧ _
    rw [addr]
    exact ⟨by decide,access⟩
  obtain ⟨u,ran,next,holds,frame⟩ := census_run F4011a0P13.row404444 ref user image i ready pc guard
  refine ⟨u,ran,holds.rip,?_,next,fun r => holds.agrees.agree (.reg r) ?_ rfl⟩
  · simp only [F4011a0P13.row404444,FastEffectSite.ofLocated,movM8Imm8Effect,storeEffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write] at frame
    change u.external = X86Proofs.memStore s.external (storeAddrAt 0x404444 am (3 + am.tail.length) (attemptState s i.bits)) (1 : BitVec 8) at frame
    rw [addr] at frame
    exact frame
  · change Component.reg r ∉ [Component.mem _ _,.rip]
    simp

/-- The initial flag store leaves both session descriptor words intact.
Their offsets differ from the flag byte even under physical page aliasing. -/
theorem fork_flag_step {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x404444)
    (access : Accessible .Memory_Write s.external 0x44e000 1) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x40444b ∧
      u.external = Machine.Platform.writeByte s.external 0x44e000 1 ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,_,base,_,_,_,_,stage⟩ := row
  obtain ⟨bx,input,output⟩ := base rfl
  obtain ⟨u,ran,rip,store,next,keep⟩ := fork_flag_store ref user image i ready pc access
  have keepWord (a v : Nat) (word : taskBytes s tid a (leBytes 4 v))
      (apart : ∀ k : Fin 4, 0x44e000 % BackingStore.pageSize ≠ (a+k.val) % BackingStore.pageSize) :
      taskBytes u tid a (leBytes 4 v) := by
    intro n hn
    exact (taskByte_store_apart store (apart ⟨n,by simpa only [leBytes,List.length_map,List.length_range] using hn⟩)).trans (word n hn)
  have rbx : (u.regValue .rbx).toNat = 0x44e040 := (congrArg BitVec.toNat (keep 3)).trans bx
  refine ⟨u,ran,rip,store,next,arm_target held ref (store.trans (LinuxUserProofs.Memory.writeByte_eq _ _ _))
    (0x40444b,0,{base := true}) (by decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  simp [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get]
  exact ⟨⟨rbx,keepWord _ _ input (by decide +kernel),keepWord _ _ output (by decide +kernel)⟩,Fin.ext stage⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
