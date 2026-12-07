import P256.Gate
import P256.Proofs.EcdhWrapper.Finish.Copy
import P256.Proofs.EcdhWrapper.Finish.Return
import P256.Proofs.EcdhWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.EcdhWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Copy the computed shared secret to the caller and return with status zero. -/
theorem correct [bindings : Bindings] {initial s : RamState} {secret peer : ByteArray}
    {slices : Array Input} {n : Nat}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices ecdhDiffieHellman initial [secret,peer] slices)
    (run : Advances (returnBoundary initial) n initial s)
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (df : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106bd5) (rsp : stackPtr s = stackPtr initial - 504)
    (data : (MemoryRegion.mk (stackPtr initial - 504).toNat 32).HasBytes s.external
      (P256.Spec.Ecdh.diffieHellman #[secret,peer]))
    (frame : MemoryWriteFrame initial s (wrapperRegions ecdhDiffieHellman initial))
    (saved : ∀ reg ∈ savedRegisters,
      memLoad s.external (stackPtr initial - BitVec.ofNat 64 reg.2) 64 = initial.regValue reg.1)
    (ret : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip)
    (out : memLoad s.external (stackPtr initial - 472) 64 = initial.regValue .rcx)
    (cap : memLoad s.external (stackPtr initial - 464) 64 = initial.regValue .r8) :
    Gate.Success ecdhDiffieHellman initial [secret,peer]
      (P256.Spec.Ecdh.diffieHellman #[secret,peer]) 32 := by
  obtain ⟨t,copy,hbt,hmt,dft,lt,gt,ipt,spt,cxt,r8t,bytes,_,_,_,_,ft,words,_⟩ :=
    Copy.correct hBindings hMachine call hb hm df loaded grow frame rip rsp out cap data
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
    exact keep.trans ret
  obtain ⟨fuel,final,unique,machine,supported,calleeSaved,direction,status,framed,result⟩ :=
    Return.correct hBindings hMachine call hbt hmt dft lt gt ipt spt cxt r8t
      savedT retT ft bytes ⟨n+12,run.trans copy⟩
  have length := Gate.readLength_of_readOutput result
  rw [diffieHellman_size] at length
  exact ⟨fuel, final, unique, machine, supported, calleeSaved, direction, status,
    length, framed, result⟩

end P256.Proofs.EcdhWrapper.Finish
