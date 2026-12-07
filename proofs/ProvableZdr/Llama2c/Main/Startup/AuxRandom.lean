import ProvableZdr.Llama2c.Main.Boot

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM

/-- Each AT_RANDOM entry comes from the loader's sixteen-byte random block.
    Its upper eight bytes are readable above the process-entry stack pointer.
    The program is static (no `PT_INTERP`), so the loader opens no interpreter. -/
theorem randomAtLaunch {p input launch ch tid s} (possible : Choice.Possible ch p)
    (load : Loader.load Machine.Profile.platform p input launch ch tid = .ok s)
    (static : p.interpreterHeader = none)
    {e : Nat × Nat} (entry : e ∈ auxv p launch (bias p ch) (layout p input launch ch).random
        (layout p input launch ch).execfn (layout p input launch ch).platform) (key : e.1 = 25) :
    (Boot.initialRsp s).toNat ≤ (BitVec.ofNat 64 e.2 + 8).toNat ∧
      Readable s.external (BitVec.ofNat 64 e.2 + 8) 8 := by
  let l := layout p input launch ch
  have value : e.2 = l.random := by
    simp only [auxv,List.mem_cons,List.not_mem_nil,or_false] at entry
    rcases entry with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
      first | rfl | exact False.elim ((by dsimp only [Prod.fst]; decide : ¬ _) key)
  have fail := (load_ok load static).1
  obtain ⟨below,start,strings⟩ := layout_metadata_below_strings p input launch ch possible fail
  change l.stackPointer + _ ≤ l.random at below
  change l.random + ch.random.length ≤ l.platform at start
  change l.platform + _ ≤ l.low at strings
  rw [possible.random] at start
  have env := placeDown_low_le (ch.stackTop-8-(input.execfn.length+1)) input.envp
  have args := placeDown_low_le (placeDown (ch.stackTop-8-(input.execfn.length+1)) input.envp).2 l.arguments
  change l.low ≤ _ at args
  have bottom := (layout_bottom_le p input launch ch).2.1
  change l.bottom ≤ l.stackPointer at bottom
  have top := possible.stackBelow
  simp only [taskSize,Syscalls.Memory.Range.taskSize,AddressSpace.userAddressLimit,BackingStore.pageSize] at top
  have limit : ch.stackTop < Memory.userLimit := by unfold Memory.userLimit; omega
  have num : (BitVec.ofNat 64 e.2 + 8).toNat = l.random + 8 := by
    rw [value,show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,←BitVec.ofNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Memory.userLimit at limit; omega)]
  have raw : Boot.initialRsp s = BitVec.ofNat 64 l.stackPointer := by
    unfold Boot.initialRsp; rw [load_ok_eq_build load static,build_capture]; rfl
  rw [raw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Memory.userLimit at limit; omega),num]
  refine ⟨by omega,⟨by rw [num]; omega,?_⟩⟩
  intro i hi
  obtain ⟨mp,found,rd,_⟩ := Linux.image_stack_rw p input launch ch possible fail (l.random+8+i)
    (by change l.bottom ≤ _; omega) (by change _ < ch.stackTop; omega)
  refine ⟨mp,?_,?_⟩
  · rw [num,load_ok_eq_build load static]
    simpa only [Memory.space,Linux.build_currentSpace,Option.getD_some] using found
  · simp [Machine.Platform.access,AddressSpace.Permissions.allows,rd]

end ProvableZdr.Llama2c.Main.Startup
