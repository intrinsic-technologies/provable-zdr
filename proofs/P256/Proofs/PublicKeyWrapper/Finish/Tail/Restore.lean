import P256.Proofs.PublicKeyWrapper.Finish.Tail.Memory
import P256.Proofs.Program.Pop
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Call.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish.Tail

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem restore_exact [bindings : Bindings] {initial t : RamState} {input : ByteArray}
    (pre : Pre initial) (state : Copied initial t input 0x10207d)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (low : (returnBoundary initial).rip.toNat < 2^32) :
    (∃ a, Advances (returnBoundary initial) 1 t a ∧ a.RIP = 0x102084 ∧ stackPtr a = stackPtr initial - 48) ∧
    (∃ g, Advances (returnBoundary initial) 7 t g ∧ g.RIP = 0x10208e ∧ stackTop g = (returnBoundary initial).rip) ∧
    ∃ u, Returns (returnBoundary initial) 8 t u ∧
      SupportedIntegerMachineState bindings.processor u ∧
      MachineRamUnitStrideDecodable bindings u ∧
      CalleeSavedRegistersUnchanged initial u ∧ DirectionFlagUnset u ∧
      u.external = t.external ∧ u.regValue .rax = t.regValue .rax := by
  have code := programLoaded_codeIn state.loaded
  obtain ⟨a,ha,ra,ea⟩ := (add_r64_imm32_effect_step 0x10207d 0x48 0xc4 296
    (by simp [RexWPrefix]) (by decide) (by decide)).advances
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice code 0x207d _ (by decide) (by decide +kernel)) state.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x2084 (by decide)))
  change (addR64Imm32Effect 0x10207d 4 296 t).Holds t a at ea
  have ma : a.external = t.external := ea.agrees.external (by simp [Component.Covers])
  have spa : stackPtr a = stackPtr initial-48 := by
    have h : stackPtr a = stackPtr t+296 := ea.writes
    rw [h,state.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have readable (u : RamState) (hm : u.external = t.external) (off : Nat) (ho : off ≤ 3832) :
      MemReadable u (stackPtr initial - BitVec.ofNat 64 off) 8 :=
    (readable_of_grow (stack_sub_readable pre.stack ho (by omega)) state.allocated).of_external_eq hm
  obtain ⟨b,hb,rb,eb⟩ := (pop_register_effect_step 0x102084 3 (by decide)).advances ra
    (programText_slice (code.of_external_eq ma) 0x2084 _ (by decide) (by decide +kernel))
    ⟨ea.rip,by rw [spa]; exact readable a ma 48 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x2085 (by decide)))
  have mb : b.external = t.external :=
    (eb.agrees.external (by simp [Component.Covers])).trans ma
  have spb : stackPtr b = stackPtr initial-40 := by
    have h : stackPtr b = stackPtr a+8 := eb.writes.2
    rw [h,spa]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savedb : b.regValue .rbx = initial.regValue .rbx := by
    have h : b.regValue .rbx = memLoad a.external (stackPtr a) 64 := eb.writes.1
    rw [h,spa,ma]
    exact state.savedRbx
  obtain ⟨c,hc,rc,ec⟩ := (pop_register_effect_step 0x102085 12 (by decide)).advances rb
    (programText_slice (code.of_external_eq mb) 0x2085 _ (by decide) (by decide +kernel))
    ⟨eb.rip,by rw [spb]; exact readable b mb 40 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x2087 (by decide)))
  have mc : c.external = t.external :=
    (ec.agrees.external (by simp [Component.Covers])).trans mb
  have spc : stackPtr c = stackPtr initial-32 := by
    have h : stackPtr c = stackPtr b+8 := ec.writes.2
    rw [h,spb]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savedc : c.regValue .r12 = initial.regValue .r12 := by
    have h : c.regValue .r12 = memLoad b.external (stackPtr b) 64 := ec.writes.1
    rw [h,spb,mb]
    exact (state.otherRegisters .r12 (by simp))
  obtain ⟨d,hd,rd,ed⟩ := (pop_register_effect_step 0x102087 13 (by decide)).advances rc
    (programText_slice (code.of_external_eq mc) 0x2087 _ (by decide) (by decide +kernel))
    ⟨ec.rip,by rw [spc]; exact readable c mc 32 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x2089 (by decide)))
  have md : d.external = t.external :=
    (ed.agrees.external (by simp [Component.Covers])).trans mc
  have spd : stackPtr d = stackPtr initial-24 := by
    have h : stackPtr d = stackPtr c+8 := ed.writes.2
    rw [h,spc]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savedd : d.regValue .r13 = initial.regValue .r13 := by
    have h : d.regValue .r13 = memLoad c.external (stackPtr c) 64 := ed.writes.1
    rw [h,spc,mc]
    exact (state.otherRegisters .r13 (by simp))
  obtain ⟨e,he,re,ee⟩ := (pop_register_effect_step 0x102089 14 (by decide)).advances rd
    (programText_slice (code.of_external_eq md) 0x2089 _ (by decide) (by decide +kernel))
    ⟨ed.rip,by rw [spd]; exact readable d md 24 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x208b (by decide)))
  have me : e.external = t.external :=
    (ee.agrees.external (by simp [Component.Covers])).trans md
  have spe : stackPtr e = stackPtr initial-16 := by
    have h : stackPtr e = stackPtr d+8 := ee.writes.2
    rw [h,spd]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savede : e.regValue .r14 = initial.regValue .r14 := by
    have h : e.regValue .r14 = memLoad d.external (stackPtr d) 64 := ee.writes.1
    rw [h,spd,md]
    exact state.savedR14
  obtain ⟨f,hf,rf,ef⟩ := (pop_register_effect_step 0x10208b 15 (by decide)).advances re
    (programText_slice (code.of_external_eq me) 0x208b _ (by decide) (by decide +kernel))
    ⟨ee.rip,by rw [spe]; exact readable e me 16 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x208d (by decide)))
  have mf : f.external = t.external :=
    (ef.agrees.external (by simp [Component.Covers])).trans me
  have spf : stackPtr f = stackPtr initial-8 := by
    have h : stackPtr f = stackPtr e+8 := ef.writes.2
    rw [h,spe]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savedf : f.regValue .r15 = initial.regValue .r15 := by
    have h : f.regValue .r15 = memLoad e.external (stackPtr e) 64 := ef.writes.1
    rw [h,spe,me]
    exact state.savedR15
  obtain ⟨g,hg,rg,eg⟩ := (pop_register_effect_step 0x10208d 5 (by decide)).advances rf
    (programText_slice (code.of_external_eq mf) 0x208d _ (by decide) (by decide +kernel))
    ⟨ef.rip,by rw [spf]; exact readable f mf 8 (by decide)⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0x208e (by decide)))
  have mg : g.external = t.external :=
    (eg.agrees.external (by simp [Component.Covers])).trans mf
  have spg : stackPtr g = stackPtr initial-0 := by
    have h : stackPtr g = stackPtr f+8 := eg.writes.2
    rw [h,spf]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have savedg : g.regValue .rbp = initial.regValue .rbp := by
    have h : g.regValue .rbp = memLoad f.external (stackPtr f) 64 := eg.writes.1
    rw [h,spf,mf]
    exact (state.otherRegisters .rbp (by simp))
  have spg' : stackPtr g = stackPtr initial := by simpa only [BitVec.ofNat_eq_ofNat,BitVec.sub_zero] using spg
  have top : stackTop g = (returnBoundary initial).rip := by
    rw [stackTop,spg']
    change memLoad g.external (stackPtr initial) 64 = _
    rw [mg]
    exact state.returnAddress
  obtain ⟨u,step,ready,effect⟩ := ret_effect_step 0x10208e g rg
    (programText_slice (code.of_external_eq mg) 0x208e _ (by decide) (by decide +kernel))
    ⟨⟨eg.rip,by rw [spg']; simpa only [BitVec.sub_zero] using readable g mg 0 (by decide)⟩,
      by rw [top]; exact low⟩
  have ret : Returns (returnBoundary initial) 1 g u := Returns.of_step step
    (effect.rip.trans top) (by
      change stackPtr u = stackPtr initial+8
      have h : stackPtr u = stackPtr g+8 := effect.writes
      rw [h,spg'])
  have frame := (((((((ea.agrees.trans eb.agrees).trans ec.agrees).trans ed.agrees).trans ee.agrees).trans ef.agrees).trans eg.agrees).trans effect.agrees)
  have seven := (((((ha.trans hb).trans hc).trans hd).trans he).trans hf).trans hg
  refine ⟨⟨a,ha,ea.rip,spa⟩,⟨g,seven,eg.rip,top⟩,u,seven.returns ret,
    supportedMachine_of_ready_agrees state.machine ready frame,
    bindingsSupported_of_ready_agrees state.bindingsSupported ready frame,?_,
    frame.directionFlagClear (by simp) state.directionFlag,
    frame.external (by simp [Component.Covers]),frame.read (n := 64) (r := 0) (by simp)⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((((((ec.agrees.trans ed.agrees).trans ee.agrees).trans ef.agrees).trans eg.agrees).trans effect.agrees).read (n := 64) (r := 3) (by simp)).trans savedb
  · exact (effect.agrees.read (n := 64) (r := 5) (by simp)).trans savedg
  · exact (((((ed.agrees.trans ee.agrees).trans ef.agrees).trans eg.agrees).trans effect.agrees).read (n := 64) (r := 12) (by simp)).trans savedc
  · exact ((((ee.agrees.trans ef.agrees).trans eg.agrees).trans effect.agrees).read (n := 64) (r := 13) (by simp)).trans savedd
  · exact (((ef.agrees.trans eg.agrees).trans effect.agrees).read (n := 64) (r := 14) (by simp)).trans savede
  · exact ((eg.agrees.trans effect.agrees).read (n := 64) (r := 15) (by simp)).trans savedf

theorem restore [bindings : Bindings] {initial t : RamState} {input : ByteArray}
    (pre : Pre initial) (state : Copied initial t input 0x10207d)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (low : (returnBoundary initial).rip.toNat < 2^32) :
    ∃ u, Returns (returnBoundary initial) 8 t u ∧
      SupportedIntegerMachineState bindings.processor u ∧
      MachineRamUnitStrideDecodable bindings u ∧
      CalleeSavedRegistersUnchanged initial u ∧ DirectionFlagUnset u ∧
      u.external = t.external ∧ u.regValue .rax = t.regValue .rax :=
  (restore_exact pre state outside low).2.2

end P256.Proofs.PublicKeyWrapper.Finish.Tail
