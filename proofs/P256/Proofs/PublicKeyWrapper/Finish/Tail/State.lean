import P256.Proofs.PublicKeyWrapper.Finish.Memory

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

abbrev tailRegions (initial : RamState) :=
  #v[registerRegion initial .rcx 8,workRegion initial]

theorem Pre.work_stack {initial : RamState} (pre : Pre initial) {a : Nat}
    (h : (workRegion initial).Contains a) : (Stack.region initial 3832).Contains a := by
  have bounds := stack_bounds pre.stack
  change (stackPtr initial).toNat-3832 ≤ a ∧ a < (stackPtr initial).toNat-3832+(3832-48) at h
  change (stackPtr initial).toNat-3832 ≤ a ∧
    a < (Stack.region initial 3832).start+(Stack.region initial 3832).size
  rw [stack_region_end]
  constructor <;> omega

theorem Pre.tail_saved {initial s t : RamState} (pre : Pre initial)
    (frame : MemoryWriteFrame s t (tailRegions initial)) {off : Nat} (bound : off ≤ 48) :
    memLoad t.external (stackPtr initial-BitVec.ofNat 64 off) 64 =
      memLoad s.external (stackPtr initial-BitVec.ofNat 64 off) 64 := by
  apply memLoad_congr
  intro i hi
  change (t.external[stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?).getD 0 = _
  rw [frame _]
  · rfl
  · intro r hr ha
    have cases : r = registerRegion initial .rcx 8 ∨ r = workRegion initial := by simpa [tailRegions] using hr
    rcases cases with rfl | rfl
    · have bigger : (registerRegion initial .rcx 73).Contains
          (stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 i).toNat := by
        change (initial.regValue .rcx).toNat ≤ _ ∧ _ < (initial.regValue .rcx).toNat+8 at ha
        change (initial.regValue .rcx).toNat ≤ _ ∧ _ < (initial.regValue .rcx).toNat+73
        exact ⟨ha.1,by omega⟩
      exact pre.separated _ bigger (pre.stack_contains (by omega) (by omega) ⟨i,hi,rfl⟩)
    · have bounds := stack_bounds pre.stack
      have sub := stack_sub_toNat pre.stack (offset := off) (by omega)
      change (stackPtr initial).toNat-3832 ≤ _ ∧
        (stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 i).toNat <
          (stackPtr initial).toNat-3832+(3832-48) at ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,sub] at ha
      have hb : i < 8 := hi
      omega

theorem Pre.tail_payload {initial s t : RamState} (pre : Pre initial)
    (frame : MemoryWriteFrame s t (tailRegions initial)) {bytes : ByteArray}
    (memory : (MemoryRegion.mk (initial.regValue .rcx+8).toNat 65).HasBytes s.external bytes) :
    (MemoryRegion.mk (initial.regValue .rcx+8).toNat 65).HasBytes t.external bytes := by
  refine ⟨memory.1,?_⟩
  intro i
  have hi : i.val < 65 := by have h : bytes.size = 65 := memory.1; have := i.isLt; omega
  have hb := memory.2 i
  change t.external[BitVec.ofNat 64 ((initial.regValue .rcx+8).toNat+i.val)]? = _
  change s.external[BitVec.ofNat 64 ((initial.regValue .rcx+8).toNat+i.val)]? = _ at hb
  simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hb ⊢
  rw [frame _]
  · exact hb
  · intro r hr ha
    have cases : r = registerRegion initial .rcx 8 ∨ r = workRegion initial := by simpa [tailRegions] using hr
    rcases cases with rfl | rfl
    · have low : (initial.regValue .rcx).toNat+73 < 2^32 := pre.outputBounded
      change (initial.regValue .rcx).toNat ≤ _ ∧
        (initial.regValue .rcx+8+BitVec.ofNat 64 i.val).toNat < (initial.regValue .rcx).toNat+8 at ha
      rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat] at ha
      change _ ∧ (((initial.regValue .rcx).toNat+8)%2^64+i.val%2^64)%2^64 < _ at ha
      omega
    · exact pre.separated _ (pre.output_contains (off := 8) (len := 65) (by decide) ⟨i.val,hi,rfl⟩)
        (pre.work_stack ha)

set_option maxHeartbeats 800000 in
theorem Copied.after_effect [Bindings] {initial s t : RamState} {input : ByteArray}
    {entry next : BitVec 64} {fuel : Nat} {cs : List Component}
    (state : Copied initial s input entry) (pre : Pre initial)
    (run : Advances (returnBoundary initial) fuel s t) (ready : ReadyToStep t)
    (agrees : AgreesExcept cs s t) (writes : WritesWithin cs (tailRegions initial))
    (kept : ∀ r ∈ [4,14,3,15,5,12,13], Component.reg r ∉ cs)
    (df : Component.df ∉ cs) (rip : t.RIP = next) : Copied initial t input next := by
  have frame := agrees.memoryWriteFrame writes
  have size : (Keys.publicKeyOfSecret #[input]).size = 65 := state.bytes.1
  have outputEq : outputRegion secretKeyPublicKey initial [input] = registerRegion initial .rcx 73 := by
    change registerRegion initial .rcx (8+(Keys.publicKeyOfSecret #[input]).size) = _
    rw [size]
  have totalFrame : MemoryWriteFrame initial t (outputRegions initial input) := by
    apply memoryWriteFrame_trans state.frame
    intro a ha
    apply frame a
    intro r hr hc
    have cases : r = registerRegion initial .rcx 8 ∨ r = workRegion initial := by simpa [tailRegions] using hr
    rcases cases with rfl | rfl
    · apply ha (outputRegion secretKeyPublicKey initial [input]) (by simp [outputRegions])
      rw [outputEq]
      change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat+8 at hc
      change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat+73
      exact ⟨hc.1,by omega⟩
    · exact ha (callStack secretKeyPublicKey initial) (by simp [outputRegions])
        (stack_contains_callStack (pre.work_stack hc))
  obtain ⟨n,previous⟩ := state.execution
  refine ⟨⟨n+fuel,previous.trans run⟩,
    bindingsSupported_of_ready_agrees state.bindingsSupported ready agrees,
    supportedMachine_of_ready_agrees state.machine ready agrees,?_,
    agrees.directionFlagClear df state.directionFlag,
    (agrees.read (n := 64) (kept 4 (by simp))).trans state.rsp,
    (agrees.read (n := 64) (kept 3 (by simp))).trans state.output,
    (agrees.read (n := 64) (kept 14 (by simp))).trans state.capacity,
    (agrees.read (n := 64) (kept 15 (by simp))).trans state.length,
    (pre.tail_saved frame (by decide)).trans state.savedRbx,
    (pre.tail_saved frame (by decide)).trans state.savedR14,
    (pre.tail_saved frame (by decide)).trans state.savedR15,?_,?_,
    fun a ha => agrees.grow a (state.allocated a ha),totalFrame,rip,
    pre.tail_payload frame state.bytes⟩
  · intro a b hf
    rw [frame a]
    · exact state.loaded a b hf
    · intro r hr hc
      have cases : r = registerRegion initial .rcx 8 ∨ r = workRegion initial := by simpa [tailRegions] using hr
      rcases cases with rfl | rfl
      · apply pre.outputAvoids a _ (.inl ⟨b,hf⟩)
        change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat+8 at hc
        change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat+73
        exact ⟨hc.1,by omega⟩
      · exact pre.stackAvoids a (pre.work_stack hc) (.inl ⟨b,hf⟩)
  · have h := pre.tail_saved frame (off := 0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (pre.tail_saved frame (off := 8) (by decide)).trans (state.otherRegisters .rbp (by simp))
    · exact (pre.tail_saved frame (off := 40) (by decide)).trans (state.otherRegisters .r12 (by simp))
    · exact (pre.tail_saved frame (off := 32) (by decide)).trans (state.otherRegisters .r13 (by simp))

end P256.Proofs.PublicKeyWrapper.Finish
