import ProvableZdr.Llama2c.Calls.Layout
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Mallocng

/-- A range apart from the heap's regions, the context and the static fields. -/
structure OffHeapRange (H : HeapState) (w : Range) : Prop where
  low : w.1.toNat + w.2 ≤ Memory.userLimit
  regions : ∀ r ∈ H.regions, NumDisjoint r.range w
  ctx : NumDisjoint (ctxAddr, ctxSize) w
  statics : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w

end ProvableZdr.Llama2c.Calls

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Mallocng

/-- The whole window as a range. -/
abbrev windowRange (rsp : BitVec 64) (below above : Nat) : Range := (rsp - BitVec.ofNat 64 below, below + above)

structure HeapHere (E : HeapEnv) (H : HeapState) (tp : BitVec 64) (keep : List Range) (m : KernelData)
    (rsp : BitVec 64) (below above : Nat) : Prop where
  window : Window m rsp below above
  inv : HeapInv E m H
  sys : HeapSys m
  errno : ErrnoOk E m tp
  tpOut : Outside rsp below above tp 8
  stackOff : OffHeapRange H (windowRange rsp below above)
  tpOff : OffHeapRange H (tp, 8)
  errnoOff : OffHeapRange H (errnoAddr tp, 4)
  auxv : H.ctx.initDone = 0 → AuxvOutside (auxvRanges (windowRange rsp below above) tp H) m
  keepOff : ∀ k ∈ keep, (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧ NumDisjoint k (ctxAddr, ctxSize) ∧
    NumDisjoint k (errnoAddr tp, 4)
  keepMapped : ∀ k ∈ keep, Readable m k.1 (max 1 k.2)

end ProvableZdr.Llama2c.Calls

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

structure StdioLayout (E : HeapEnv) (tp rsp : Ptr) (below above : Nat) : Prop where
  codeEq : E.code = code
  text : (0x401000, 0x11056) ∈ E.foreign
  rodata : (0x413000, 0x2de8) ∈ E.foreign
  dataSeg : (0x416fa0, 0x1220) ∈ E.foreign
  tpEq : tp = 0x418078
  stackForeign : FileHeap.Foreign E (rsp - BitVec.ofNat 64 below) (below + above)
  stackBase : 0x419000 ≤ rsp.toNat - below

end ProvableZdr.Llama2c.ReadCheckpoint
