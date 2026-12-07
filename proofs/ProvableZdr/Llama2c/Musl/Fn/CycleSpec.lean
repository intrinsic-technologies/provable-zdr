import ProvableZdr.Llama2c.Musl.Fn.Memcpy

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- An activation of `cycle(width, ar, n)` together with the initial pointers `ar[0..n-1]`. -/
structure CycleCtx where
  call : Call
  ptrs : Nat → BitVec 64

def CycleCtx.width (c : CycleCtx) : Nat := (word c.call.args 7).toNat
def CycleCtx.ar (c : CycleCtx) : BitVec 64 := word c.call.args 6
def CycleCtx.n (c : CycleCtx) : Nat := ((word c.call.args 2).setWidth 32).toNat

/-- The memory write footprint of `cycle`: its 304-byte stack frame, the pointer array `ar[0..n]`,
and the `n` element buffers `(ptrs k, width)`. -/
def cycleWrites (c : CycleCtx) : List Range :=
  (c.call.rsp - 304, 304) :: (c.ar, 8 * (c.n + 1)) ::
    (List.range c.n).map fun k => (c.ptrs k, c.width)

/-- **`cycle(width, ar, n)`** (RDI, RSI, EDX): house-style footprint, ABI frame, and termination
contract on `runq`. -/
def cycleSpec (code : CodeMap) : FnSpec KernelData where
  Ctx := CycleCtx
  pre c args m :=
    c.call.Holds args m ∧ AllInjective m ∧
    c.call.args[22].get 1 = 0 ∧
    1 ≤ c.n ∧ c.n < 2 ^ 31 ∧
    304 ≤ c.call.rsp.toNat ∧
    Readable m (c.call.rsp - 304) 312 ∧
    Writable code m (c.call.rsp - 304) 304 ∧
    c.call.ret.toNat < Memory.userLimit ∧
    Readable m c.ar (8 * (c.n + 1)) ∧
    Writable code m c.ar (8 * (c.n + 1)) ∧
    NumDisjoint (c.call.rsp - 304, 312) (c.ar, 8 * (c.n + 1)) ∧
    (∀ k < c.n,
      memLoad m (c.ar + BitVec.ofNat 64 (8 * k)) 64 = c.ptrs k ∧
      Readable m (c.ptrs k) c.width ∧ Writable code m (c.ptrs k) c.width ∧
      NumDisjoint (c.call.rsp - 304, 312) (c.ptrs k, c.width) ∧
      NumDisjoint (c.ar, 8 * (c.n + 1)) (c.ptrs k, c.width)) ∧
    (∀ j < c.n, ∀ k < c.n, j ≠ k →
      NumDisjoint (c.ptrs j, c.width) (c.ptrs k, c.width))
  post c o :=
    c.call.Returns o ∧
    o.values[22] = c.call.args[22] ∧
    KeptBytes c.call.mem o.store (cycleWrites c)

end ProvableZdr.Llama2c
