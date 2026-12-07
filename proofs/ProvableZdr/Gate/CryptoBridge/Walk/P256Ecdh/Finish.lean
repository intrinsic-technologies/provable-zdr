import P256.Proofs.EcdhWrapper.Finish
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.CopyOutput
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Scrub
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Control
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Restore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

open Finish.Return in
include v rc ep call machine valid fp src in
private theorem afterOutput {tick s} (base : EcdhAt v tick 0x106c0c)
    (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s)
    (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (direction : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP=0x106c0c) (rsp : stackPtr s=stackPtr initial-504)
    (output : s.regValue .rcx=initial.regValue .rcx)
    (capacity : s.regValue .r8=initial.regValue .r8)
    (saved : ∀ reg ∈ savedRegisters,
      memLoad s.external (stackPtr initial-BitVec.ofNat 64 reg.2) 64=initial.regValue reg.1)
    (returnAddress : memLoad s.external (stackPtr initial) 64=(returnBoundary initial).rip) :
    EcdhReturned v (tick+49) := by
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨a,ra,readyA,loadedA,ripA,ga⟩ := zero raw outside (readyToStep hm hb) loaded grow rsp rip
  have capA : 7<(a.regValue .r8).toNat := by
    have h : a.regValue .r8=initial.regValue .r8 := (ga.read (n := 64) (r := 8) (by simp)).trans capacity
    rw [h]
    have := Finish.Copy.capacity raw
    omega
  obtain ⟨b,rb,readyB,ripB,count,gb⟩ := control outside readyA loadedA ripA capA
  have memB := gb.external (by simp [Component.Covers])
  have loadedB : ProgramLoaded b := by simpa only [ProgramLoaded,memB] using loadedA
  have outB : b.regValue .rcx=initial.regValue .rcx :=
    ((ga.trans gb).read (n := 64) (r := 1) (by simp)).trans output
  have growB := fun a h ↦ gb.grow a (ga.grow a (grow a h))
  have writable := (Finish.Copy.output_writable raw growB).add 0 (len := 8) (by decide)
  have apart := Finish.Copy.output_code raw (off := 0) (len := 8) (pc := 0x6cd5) (n := 7)
    (by decide) (by decide)
  obtain ⟨c,runC,readyC,ripC,status,length,gc⟩ := store outside readyB loadedB ripB outB count
    (by simpa only [BitVec.add_zero] using writable)
    (by simpa only [BitVec.add_zero,Extracted.textAddress,BitVec.reduceAdd,BitVec.ofNat_eq_ofNat] using apart)
  have total : AgreesExcept (components initial) s c := ((ga.trans gb).trans gc).mono (by simp [components])
  have growC := fun a h ↦ total.grow a (grow a h)
  have savedC : ∀ reg ∈ savedRegisters,
      memLoad c.external (stackPtr initial-BitVec.ofNat 64 reg.2) 64=initial.regValue reg.1 := by
    intro reg hr
    have bound : reg.2≤48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (stack_word raw total bound).trans (saved reg hr)
  have returnC : memLoad c.external (stackPtr initial) 64=(returnBoundary initial).rip := by
    have h := stack_word raw total (off := 0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans returnAddress
  have at32 := ecdh_scrub v rc ep call machine valid fp src base path rip rsp
  have at38 := ecdh_return_control v rc ep call machine valid fp src at32 (path.trans ra) readyA loadedA ripA capA
  have at41 := ecdh_return_header v rc ep call machine valid fp src at38 ((path.trans ra).trans rb) outB
  exact ecdh_restore v rc ep call machine valid fp src at41 (((path.trans ra).trans rb).trans runC)
    (bindingsSupported_of_ready_agrees hb readyC total) (supportedMachine_of_ready_agrees hm readyC total)
    (loaded_after raw loaded total) (total.directionFlagClear (by simp [components]) direction) growC
    ((total.read (n := 64) (r := 4) (by simp [components])).trans rsp) savedC returnC ripC

include v rc ep call machine valid fp src in
/-- From the successful return of the DH routine, pair the output copy, scrub,
status and length stores, register restoration, and the outer RET. -/
theorem ecdh_finish {tick s live} (base : EcdhAt v tick 0x106bd5 live)
    (path : Advances (returnBoundary initial) tick initial s)
    (hb : MachineRamUnitStrideDecodable bodyBindings s)
    (hm : SupportedIntegerMachineState bodyBindings.processor s)
    (df : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106bd5) (rsp : stackPtr s = stackPtr initial - 504)
    (data : (MemoryRegion.mk (stackPtr initial - 504).toNat 32).HasBytes s.external
      (P256.Spec.Ecdh.diffieHellman #[args.1,args.2]))
    (frame : MemoryWriteFrame initial s (wrapperRegions ecdhDiffieHellman initial))
    (saved : ∀ reg ∈ savedRegisters,
      memLoad s.external (stackPtr initial - BitVec.ofNat 64 reg.2) 64 = initial.regValue reg.1)
    (word : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip)
    (out : memLoad s.external (stackPtr initial - 472) 64 = initial.regValue .rcx)
    (cap : memLoad s.external (stackPtr initial - 464) 64 = initial.regValue .r8) :
    EcdhReturned v (tick+61) := by
  have raw := valid.choose_spec
  have at12 := ecdh_copy_output v rc ep call machine valid fp src base path (readyToStep hm hb) loaded grow rsp rip out cap
  obtain ⟨t,copy,hbt,hmt,dft,lt,gt,ipt,spt,cxt,r8t,bytes,_,_,_,_,ft,words,_⟩ :=
    Finish.Copy.correct machine.1 machine.2 raw hb hm df loaded grow frame rip rsp out cap data
  have savedT : ∀ reg ∈ savedRegisters,
      memLoad t.external (stackPtr initial-BitVec.ofNat 64 reg.2) 64 =
        initial.regValue reg.1 := by
    intro reg member
    have bound : reg.2 ≤ 48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (words reg.2 64 (by omega) (by omega)).trans (saved reg member)
  have retT : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip := by
    have keep := words 0 64 (by decide) (by decide)
    simp only [BitVec.sub_zero] at keep
    exact keep.trans word
  exact afterOutput v rc ep call machine valid fp src at12 (path.trans copy) hbt hmt dft lt gt ipt spt cxt r8t savedT retT

end
end ProvableZdr.Gate.CryptoBridge.P256Body
