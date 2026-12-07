import ProvableZdr.Llama2c.Launch.Safety
import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c

/-- The raw entry stack carries the twelve release words followed by NULL.
    Each pointed-to string has seven readable bytes beyond its NUL, enough
    for strlen's aligned word at any byte of the string or its terminator. -/
structure LaunchArgs (m : KernelData) (rsp : BitVec 64) (ptr : Fin 12 → BitVec 64) : Prop where
  argc : Readable m rsp 8 ∧ memLoad m rsp 64=12
  range : rsp.toNat+112≤Memory.userLimit
  slot : ∀ i : Fin 12, let a := rsp+8+BitVec.ofNat 64 (8*i.val)
    Readable m a 8 ∧ memLoad m a 64=ptr i
  last : Readable m (rsp+104) 8 ∧ memLoad m (rsp+104) 64=0
  strings : ∀ i : Fin 12, let bs := releaseArgv.getD i.val []
    rsp.toNat≤(ptr i).toNat ∧ CString m (ptr i) bs ∧ Readable m (ptr i) (bs.length+8)
  pathLimit : ∀ i : Fin 12, (ptr i).toNat+8≤AddressSpace.userAddressLimit

theorem launchArgs {s tid launch input}
    (h : Launch.Startup elfBytes s tid launch input) :
    ∃ ptr, LaunchArgs s.external ((Machine.ThreadContext.capture s).get .rsp) ptr := by
  obtain ⟨p,ch,read,possible,load⟩ := h.loaded
  have static := elf_static read
  let l := layout p input launch ch
  let rsp := (Machine.ThreadContext.capture s).get .rsp
  have args : l.arguments=releaseArgv := by
    change (if input.argv.isEmpty then [[]] else input.argv)=_
    rw [h.argv]; rfl
  have argc : l.arguments.length=12 := args ▸ rfl
  have count : max 1 input.argv.length=12 := by rw [h.argv]; decide
  have fail := (load_ok load static).1
  have lower := layout_stackPointer_lower p input launch ch possible fail
  have top := possible.stackBelow
  have random := possible.stackRange
  simp only [taskSize,Syscalls.Memory.Range.taskSize,AddressSpace.userAddressLimit,BackingStore.pageSize,
    stackRandomPages,pageSize] at top random
  have below : ch.stackTop<Memory.userLimit := by unfold Memory.userLimit; omega
  have spos : 0<l.stackPointer := by change _≤l.stackPointer at lower; omega
  have spLow : l.stackPointer≤l.low := layout_stackPointer_le_low ..
  have bottom : l.bottom≤l.stackPointer := (layout_bottom_le p input launch ch).2.1
  have spTop : l.stackPointer<ch.stackTop := layout_stackPointer_lt p input launch ch possible
  have spWord : rsp=BitVec.ofNat 64 l.stackPointer := by
    unfold rsp; rw [load_ok_eq_build load static,build_capture]; rfl
  have spNat : rsp.toNat=l.stackPointer := by
    rw [spWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Memory.userLimit at below; omega)]
  let ptr (i : Fin 12) := BitVec.ofNat 64 (l.argv.getD i.val 0)
  have placed (i : Fin 12) :
      let a := l.argv.getD i.val 0
      let bs := releaseArgv.getD i.val []
      l.low≤a ∧ a+bs.length+8≤ch.stackTop ∧ (ptr i).toNat=a := by
    let a := l.argv.getD i.val 0
    let bs := releaseArgv.getD i.val []
    have index : i.val<l.arguments.length := by rw [argc]; exact i.isLt
    have ends := Linux.placed_bounds (placeDown (ch.stackTop-8-(input.execfn.length+1)) input.envp).2
      l.arguments (show 0<l.low by omega) i.val index
    change l.low≤a ∧ a+(l.arguments.getD i.val []).length+1≤_ at ends
    rw [args] at ends
    have env := placeDown_low_le (ch.stackTop-8-(input.execfn.length+1)) input.envp
    have hi : a+bs.length+8≤ch.stackTop := by unfold bs; omega
    have nat : (ptr i).toNat=a := by
      change (BitVec.ofNat 64 a).toNat=a
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Memory.userLimit at below; omega)]
    exact ⟨ends.1,hi,nat⟩
  refine ⟨ptr,?_,?_,?_,?_,?_,?_⟩
  · have n : 0<l.table.length := by change 0<([l.arguments.length]++_ : List Nat).length; simp
    have w := table_word_of_load p input launch ch tid s possible load static 0 n
    have rd := table_readable_of_load p input launch ch tid s possible load static 0 8 (by rw [flatMap_word_length]; change 0+8≤l.table.length*8; omega)
    have addr : rsp+BitVec.ofNat 64 0=rsp := by bv_omega
    change Readable s.external (rsp+BitVec.ofNat 64 0) 8 at rd
    change memLoad s.external (rsp+BitVec.ofNat 64 0) 64=BitVec.ofNat 64 l.arguments.length at w
    rw [addr,argc] at w
    rw [addr] at rd
    exact ⟨rd,w⟩
  · rw [spNat]; unfold Memory.userLimit; omega
  · intro i
    have slot := argv_slot_of_load p input launch ch tid s possible load static i.val (by rw [count]; omega)
    have addr : rsp+8+BitVec.ofNat 64 (8*i.val)=rsp+BitVec.ofNat 64 (8*(i.val+1)) := by
      rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]; bv_omega
    exact addr ▸ ⟨slot.1,slot.2.1⟩
  · obtain ⟨rd,val,z⟩ := argv_slot_of_load p input launch ch tid s possible load static 12 (by omega)
    exact ⟨rd,val.trans (z.mpr count.symm)⟩
  · intro i
    let a := l.argv.getD i.val 0
    let bs := releaseArgv.getD i.val []
    have index : i.val<l.arguments.length := by rw [argc]; exact i.isLt
    obtain ⟨ends,hi,nat⟩ : l.low≤a ∧ a+bs.length+8≤ch.stackTop ∧ (ptr i).toNat=a := placed i
    have wide : Readable s.external (ptr i) (bs.length+8) := by
      refine ⟨by rw [nat]; omega,?_⟩
      intro j hj
      obtain ⟨mp,found,read,_⟩ := Linux.image_stack_rw p input launch ch possible fail (a+j) (by change l.bottom≤a+j; omega) (by change a+j<ch.stackTop; omega)
      refine ⟨mp,?_,?_⟩
      · rw [nat,load_ok_eq_build load static]; simpa only [Memory.space,Linux.build_currentSpace,Option.getD_some] using found
      · simp [Machine.Platform.access,AddressSpace.Permissions.allows,read]
    change rsp.toNat≤(ptr i).toNat ∧ CString s.external (ptr i) bs ∧ Readable s.external (ptr i) (bs.length+8)
    refine ⟨by rw [spNat,nat]; omega,⟨?_,wide.sub (Nat.le_refl _) (by omega),?_⟩,wide⟩
    · exact (show ∀ j : Fin 12, 0∉releaseArgv.getD j.val [] by decide +kernel) i
    · intro j hj
      have bound : j≤bs.length := by simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.lt_succ_iff] using hj
      have byte := (argument_byte_of_load p input launch ch tid s possible load static i.val index j
        (by change j≤(l.arguments.getD i.val []).length; rwa [args])).2
      change memLoad s.external (ptr i+BitVec.ofNat 64 j) 8=((l.arguments.getD i.val []++[0]).getD j 0).toBitVec at byte
      rw [args] at byte
      change memLoad s.external (ptr i+BitVec.ofNat 64 j) 8=((bs++[0]).getD j 0).toBitVec at byte
      rwa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at byte
  · intro i
    obtain ⟨_,hi,nat⟩ := placed i
    rw [nat]
    exact Nat.le_trans (by omega) (show ch.stackTop ≤ AddressSpace.userAddressLimit from possible.stackBelow)

end ProvableZdr.Llama2c.Main.Argv
