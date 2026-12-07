import P256.Proofs.EcdhWrapper.Nonzero
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarBranches
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackBlocks
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ZeroCall

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
open P256.Proofs.EcdhWrapper.Nonzero
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

/-- Clear the zero operand, compare it with the selected scalar, and return its
nonzero bit through Choice on the same prefix as the raw stack frame. -/
theorem ecdh_nonzero {h e ret state initial args f g n m tick s live}
    (eqRows : EcdhScalarZeroRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x1068d7 live) (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s) (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x1068d7) (rsp : stackPtr s = stackPtr initial-504)
    (r14 : s.regValue .r14 = stackPtr initial-264)
    (scalar : Nat256At s (stackPtr initial-264) (Arith.uint args.1)) :
    ∃ fuel u, Advances (returnBoundary initial) fuel s u ∧
      u.RIP = 0x106923 ∧ stackPtr u = stackPtr initial-504 ∧
      (u.regValue .rax).setWidth 8 = 1 ∧
      Nat256At u (stackPtr initial-264) (Arith.uint args.1) ∧
      CalleeSavedRegistersUnchanged s u ∧
      MachineRamUnitStrideDecodable bodyBindings u ∧
      SupportedIntegerMachineState bodyBindings.processor u ∧ DirectionFlagUnset u ∧
      ProgramLoaded u ∧
      (∀ a : BitVec 64, (initial.external[a]?).isSome → (u.external[a]?).isSome) ∧
      u.MXCSR = s.MXCSR ∧ u.FP87_Control = s.FP87_Control ∧
      MemoryWriteFrame s u #v[ScalarFrame.Work.region initial 4104 304] ∧
      AgreesExcept (clobbers initial) s u ∧ EcdhAt v (tick+fuel) 0x106923 := by
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  have positive : 0 < Arith.uint args.1 := ((arguments_iff args.1 args.2).mp raw.argumentsValid).2.1
  obtain ⟨a,ra,readyA,ripA,spA,zeroA,ga⟩ := Nonzero.clear_exact raw outside
    (readyToStep hm hb) loaded grow rip rsp
  have loadedA := Nonzero.loaded_after raw ga loaded
  obtain ⟨b,rb,readyB,ripB,diB,siB,gb⟩ := Nonzero.arguments outside readyA loadedA ripA
  have gab : AgreesExcept (Nonzero.clobbers initial) s b := (ga.trans gb).mono (by simp [clobbers])
  have spB : stackPtr b = stackPtr initial-504 :=
    (gb.read (n := 64) (r := 4) (by simp)).trans spA
  have di : b.regValue .rdi = stackPtr initial-264 :=
    diB.trans ((ga.read (n := 64) (r := 14) (by simp [clobbers])).trans r14)
  have si : b.regValue .rsi = stackPtr initial-336 := by
    rw [siB,spA]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have memB := gb.external (by simp [Component.Covers])
  have zeroB : Nat256At b (stackPtr initial-336) 0 := by
    simpa only [Nat256At,memB] using zeroA
  have atB := ecdh_zero_arguments v rc ep call machine valid fp src base path rip rsp
  have toB := path.trans (ra.trans rb)
  obtain ⟨k,c,eqRun,readyC,ripC,spC,valC,gc,atC⟩ := ecdh_zero_call eqRows v rc ep call machine valid fp src atB
    toB outside (bindingsSupported_of_ready_agrees hb readyB gab) (supportedMachine_of_ready_agrees hm readyB gab)
    (gab.directionFlagClear (by simp [Nonzero.clobbers]) direction) (Nonzero.loaded_after raw gab loaded)
    (fun a ha => gab.grow a (grow a ha)) ripB spB di si (scalar_preserved raw.stackAvailable.1 gab scalar) zeroB
  have gac : AgreesExcept (Nonzero.clobbers initial) s c := (gab.trans gc).mono (by simp)
  have toC : Advances (returnBoundary initial) (tick+6+1+k) initial c := by
    simpa only [← Nat.add_assoc,show tick+4+2=tick+6 by omega] using toB.trans eqRun
  have al : (c.regValue .rax).setWidth 8 = 0 := by simpa [Nat.ne_of_gt positive] using valC
  obtain ⟨u,nine,readyU,ripU,spU,one,gu,rows⟩ := ecdh_invert_choice v rc ep call machine valid fp src
    atC toC readyC (Nonzero.loaded_after raw gac loaded) (fun a ha => gac.grow a (grow a ha)) ripC spC al
  have total : AgreesExcept (Nonzero.clobbers initial) s u := (gac.trans gu).mono (by simp)
  have ticks := ((ra.trans rb).trans eqRun).trans nine
  refine ⟨_,u,ticks,ripU,spU,?_,scalar_preserved raw.stackAvailable.1 total scalar,?_,
    bindingsSupported_of_ready_agrees hb readyU total,supportedMachine_of_ready_agrees hm readyU total,
    total.directionFlagClear (by simp [Nonzero.clobbers]) direction, Nonzero.loaded_after raw total loaded,
    (fun a ha => total.grow a (grow a ha)),total.mxcsr (by simp [Nonzero.clobbers]),
    total.fcw (by simp [Nonzero.clobbers]),total.memoryWriteFrame (writes raw.stackAvailable.1),total,?_⟩
  · rw [one]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact total.read (n := 64) (r := 3) (by simp [clobbers])
    · exact total.read (n := 64) (r := 5) (by simp [clobbers])
    · exact total.read (n := 64) (r := 12) (by simp [clobbers])
    · exact total.read (n := 64) (r := 13) (by simp [clobbers])
    · exact total.read (n := 64) (r := 14) (by simp [clobbers])
    · exact total.read (n := 64) (r := 15) (by simp [clobbers])
  · simpa only [← Nat.add_assoc,show tick+4+2=tick+6 by omega] using rows

end ProvableZdr.Gate.CryptoBridge.P256Body
