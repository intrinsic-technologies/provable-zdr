import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.SelectEntry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

/-- The shared selection routine reads both scalar inputs and copies the second when CL is one. -/
abbrev EcdhScalarSelectRows : Prop :=
  ∀ value : Nat,
    NestedRows 0x113260 32 16 (fun s => [registerRegion s .rsi 32, registerRegion s .rdx 32])
      (fun s b => CalleePre s b 0x113260 32 32 16 ∧ MemReadable s (s.regValue .rdx) 32 ∧
        RangeApart (stackPtr s-1) 1 (s.regValue .rdx) 32 ∧
        Nat256At s (s.regValue .rdx) value ∧ (s.regValue .rcx).setWidth 8 = 1)
      (fun s t => Nat256At t (s.regValue .rdi) value)

/-- The wrapper resumes at 0x1068d7 with the accepted scalar in its 32-byte stack slot. -/
theorem ecdh_select_return {h e ret state initial args f g n m tick c live}
    (provider : EcdhScalarSelectRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x113260 live) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x113260 32 32 16)
    (scalar : Nat256At c (c.regValue .rdx) (Arith.uint args.1)) (choice : (c.regValue .rcx).setWidth 8 = 1)
    (stack : stackPtr c = stackPtr initial-512) (dst : c.regValue .rdi = stackPtr initial-264)
    (fallback : c.regValue .rsi = stackPtr initial-456) (value : c.regValue .rdx = stackPtr initial-128)
    (retPC : (returnBoundary c).rip = 0x1068d7) :
    ∃ count t, Advances (returnBoundary initial) count c t ∧ CalleeResult c t (returnBoundary initial) 32 16 ∧
      Nat256At t (stackPtr initial-264) (Arith.uint args.1) ∧ EcdhAt v (tick+count) 0x1068d7 (fun _ => False) := by
  have readable : MemReadable c (c.regValue .rdx) 32 := by
    constructor
    · rw [value]
      exact (stack_sub_readable valid.choose_spec.stackAvailable.1 (offset := 128) (len := 32)
        (by decide) (by decide)).low
    · intro i hi
      rw [scalar.2 i hi]
      rfl
  have apart : RangeApart (stackPtr c-1) 1 (c.regValue .rdx) 32 := by
    rw [stack,value,BitVec.sub_sub]
    exact stack_sub_apart valid.choose_spec.stackAvailable.1 (a := 513) (b := 128)
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have readFallback := ecdh_nested_reads v rc ep call valid fp src (offset := 456) (bytes := 32)
    fallback (by decide) (by decide)
  have readValue := ecdh_nested_reads v rc ep call valid fp src (offset := 128) (bytes := 32)
    value (by decide) (by decide)
  have room := ecdh_nested_dest v call valid (offset := 264) (depth := 512) (bytes := 32) (reserve := 16)
    dst stack (by decide) (by decide) (by decide)
  obtain ⟨count,t,run,result,selected,after⟩ := provider (Arith.uint args.1) .ecdh rfl args v rc ep call
    machine valid fp src path (nestedEntry base) ⟨pre,readable,apart,scalar,choice⟩
    (by simpa using And.intro readFallback readValue) room
  exact ⟨count,t,run,result,dst ▸ selected,retPC ▸ after⟩

/-- From the wrapper entry through both scalar calls. The raw prefix facts and
the paired rows refer to the same selected scalar and the same return tick. -/
theorem ecdh_decoded_selected {h e ret state initial args f g n m}
    (decode : EcdhScalarRows) (selectRows : EcdhScalarSelectRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entryPC : e.after.RIP.toNat = ecdhOp.entry) (obs : ecdhOp.observed e.after args) :
    ∃ tick first decoded cleared called t, Scalar.Entry initial first args.1 ∧
      CalleeResult first decoded (returnBoundary initial) 33 72 ∧
      (Scalar.clearEffect decoded).Holds decoded cleared ∧
      AgreesExcept (Scalar.selectComponents initial) cleared called ∧
      CalleeResult called t (returnBoundary initial) 32 16 ∧ stackPtr called = stackPtr initial-512 ∧
      called.regValue .rdi = stackPtr initial-264 ∧ Advances (returnBoundary initial) tick initial t ∧
      t.RIP = 0x1068d7 ∧ stackPtr t = stackPtr initial-504 ∧ t.regValue .r14=stackPtr initial-264 ∧
      (t.regValue .rbp).setWidth 8 = 1 ∧ Nat256At t (stackPtr initial-264) (Arith.uint args.1) ∧
      EcdhAt v tick 0x1068d7 (fun _ => False) := by
  obtain ⟨k,first,d,entry,toFirst,runDecode,dr,value,tag,_,atDecoded⟩ :=
    ecdh_scalar_return v rc ep call machine valid fp src decode entryPC obs
  have path := toFirst.trans runDecode
  obtain ⟨a,c,push,clear,fallback,pre,input,flag,sp,out,addr,r14,rbp,retPC,ag,atCall⟩ :=
    ecdh_select_entry v rc ep call machine valid fp src atDecoded path entry dr value tag
  have called := path.trans push
  obtain ⟨l,t,steps,result,selected,after⟩ := ecdh_select_return selectRows v rc ep call machine valid fp src
    atCall called pre input flag sp out fallback addr retPC
  refine ⟨_,first,d,a,c,t,entry,dr,clear,ag,result,sp,out,called.trans steps,result.rip.trans retPC,?_,
    (result.calleeSaved .r14 (by simp)).trans r14,
    (congrArg (BitVec.setWidth 8) (result.calleeSaved .rbp (by simp))).trans rbp,selected,after⟩
  have back : stackPtr t = stackPtr c+8 := result.rsp
  rw [back,sp]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end ProvableZdr.Gate.CryptoBridge.P256Body
