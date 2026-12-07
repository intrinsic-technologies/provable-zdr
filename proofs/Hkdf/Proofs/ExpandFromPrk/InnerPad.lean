import Hkdf.Proofs.ExpandFromPrk.KeyContext
import Hkdf.Proofs.Common.ExtractCaller.NormalizedPad
import Hkdf.Proofs.Common.ExtractCaller.PadEntry
import Hkdf.Proofs.Common.Pad.Loop

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem innerPad [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (running : Running initial s) (ctx : Key.Context s (returnBoundary initial) prk)
    (norm : ∃ u, CalleeResult s u (returnBoundary initial) 64 720 ∧
      (registerRegion s .rdi 64).HasBytes u.external (HMAC.keyBlock prk))
    (sp : stackPtr s = stackPtr initial - 384) (dst : s.regValue .rdi = stackPtr initial - 192)
    (ret : returnBoundary s = ⟨0x20001263, stackPtr initial - 376⟩) :
    ∃ u t, Running initial u ∧ stackPtr u = stackPtr initial - 376 ∧
      MemoryWriteFrame s u #v[registerRegion s .rdi 64, Stack.region s 720] ∧ PreservesABI s u ∧
      (∃ fuel, Advances (returnBoundary initial) fuel u t) ∧ ReadyToStep t ∧
      t.RIP = 0x2000129a ∧ AgreesExcept (Pad.components (stackPtr initial - 192)) u t ∧
      (⟨(stackPtr initial - 192).toNat, 64⟩ : MemoryRegion).HasBytes t.external
        (HMAC.xorPad (HMAC.keyBlock prk) 0x36) := by
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨_, u, _, ready, runU, spU, pad, frameU, abi⟩ :=
    ExtractCaller.Normalize.to_pad_of_normalized (v := .v101270) call.stack avoid running ctx
      norm keyLayout sp dst ret rfl rfl (by
        intro t current pc
        have nop : StepEffect (σ := Ram) (fun s => s.RIP = 0x20001268)
            (codeRange 0x20001268 [0x0f,0x1f,0x84,0,0,0,0,0]) (fun _ => nopEffect 0x20001268 8) :=
          nop_m_effect_step _ [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0))
            (by decide +kernel) rfl rfl
        obtain ⟨v, exec, readyV, _, _, ip, index, agrees, mem⟩ :=
          ExtractCaller.PadEntry.mov_eax_three_nop (offset := 0x1263) nop
            (supportedMachine_readyToStep current.machine) current.machine current.loaded ctx.outerBoundary pc
            (by decide) (by decide +kernel) (by decide +kernel)
        exact ⟨v, exec, readyV, ip, index, agrees, mem⟩)
  obtain ⟨n, t, exec, readyT, ip, _, agrees, bytes⟩ := Pad.contract_of_loop rfl pad ready ctx.outerBoundary
  exact ⟨u, t, runU, spU, frameU, abi, ⟨n, exec⟩, readyT, ip, agrees, bytes⟩

end Hkdf.Proofs.ExpandFromPrk
