import Hkdf.Proofs.Common.ExtractCaller.NormalizedPad
import Hkdf.Proofs.Common.Machine.Boundary
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.ExtractCaller.KeyContext
import Hkdf.Proofs.Common.ExtractCaller.PadEntry
import Hkdf.Proofs.Common.Pad.Interface
import Hkdf.Proofs.Key
import X86Proofs.Refine.Lemma.Store

set_option autoImplicit false

namespace Hkdf.Proofs.Common.ExtractCaller.Normalize

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.CallFrame

theorem to_pad [bindings : Bindings] {initial s : RamState}
    {routine : Routine} {salt : Option ByteArray} {inputs : Array Input}
    {v : Pad.Variant} {returnPC : BitVec 64}
    (call : ValidExtractCall routine initial salt inputs)
    (running : Running initial (returnBoundary initial)
      #v[Stack.region initial routine.minStackBytes] s)
    (ctx : Key.Context s (returnBoundary initial) (Standard.saltKey salt))
    (layout : Hkdf.Proofs.Common.CallFrame.StackCallLayout routine.minStackBytes 32 64 720)
    (rsp : stackPtr s = stackPtr initial - BitVec.ofNat 64 layout.stackOffset)
    (output : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
    (ret : returnBoundary s =
      ⟨returnPC, stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8)⟩)
    (first : (Pad.layout v).first = 3)
    (buffer : layout.stackOffset = layout.outputOffset + (Pad.layout v).bufferOffset + 8)
    (entry : ∀ u, Running initial (returnBoundary initial)
        #v[Stack.region initial routine.minStackBytes] u → u.RIP = returnPC →
      ∃ t, Advances (returnBoundary initial) 2 u t ∧ ReadyToStep t ∧
        t.RIP = v.entry ∧ t.regValue .rax = 3 ∧
        AgreesExcept [.reg 0, .rip] u t ∧ t.external = u.external) :
    ∃ fuel t, Advances (returnBoundary initial) fuel initial t ∧ ReadyToStep t ∧
      Running initial (returnBoundary initial)
        #v[Stack.region initial routine.minStackBytes] t ∧
      t.regValue .rsp = stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8) ∧
      Pad.Pre v (returnBoundary initial) t
        (stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
        (HMAC.keyBlock (Standard.saltKey salt)) ∧
      MemoryWriteFrame s t #v[registerRegion s .rdi 64, Stack.region s 720] ∧
      Hkdf.Proofs.Program.PreservesABI s t := by
  exact to_pad_of_normalized call.stack (call.stackSeparation.2 _ (by simp)).2 running ctx
    (Key.normalize_correct ctx) layout rsp output ret first buffer entry

theorem standard [bindings : Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (call : ValidExtractCall hkdfSha256Extract initial salt inputs)
    (running : Running initial (returnBoundary initial)
      #v[Stack.region initial hkdfSha256Extract.minStackBytes] s)
    (ctx : Key.Context s (returnBoundary initial) (Standard.saltKey salt))
    (rsp : stackPtr s = stackPtr initial - 528)
    (output : s.regValue .rdi = stackPtr initial - 400)
    (ret : returnBoundary s = ⟨0x20001497, stackPtr initial - 520⟩) :
    ∃ fuel t, Advances (returnBoundary initial) fuel initial t ∧ ReadyToStep t ∧
      Running initial (returnBoundary initial)
        #v[Stack.region initial hkdfSha256Extract.minStackBytes] t ∧
      t.regValue .rsp = stackPtr initial - 520 ∧
      Pad.Pre .v1014a0 (returnBoundary initial) t (stackPtr initial - 400)
        (HMAC.keyBlock (Standard.saltKey salt)) ∧
      MemoryWriteFrame s t #v[registerRegion s .rdi 64, Stack.region s 720] ∧
      Hkdf.Proofs.Program.PreservesABI s t := by
  apply to_pad call running ctx KeyContext.standardLayout rsp output ret (by rfl) (by rfl)
  intro u current ripU
  obtain ⟨t, run, ready, _, _, ripT, index, frame, memory⟩ := PadEntry.standard
    (Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep current.machine)
    current.machine current.loaded ctx.outerBoundary ripU
  exact ⟨t, run, ready, ripT, index, frame, memory⟩

end Hkdf.Proofs.Common.ExtractCaller.Normalize
