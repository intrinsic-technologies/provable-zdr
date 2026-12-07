import P256.Proofs.Program.Code
import P256.Proofs.Program.Input
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Curve.LinearCombination.NafReverse.Load
import P256.Proofs.Common.Curve.LinearCombination.NafReverse.Store
import P256.Proofs.Common.Encoding.Serialize.Tail.ByteOps.Store

set_option autoImplicit false

namespace P256.Proofs.Pkcs8

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions

variable {input : ByteArray} {s : RamState}

@[x86_local] theorem copyByteStore_local (p : BitVec 64) (len : Nat)
    (am : AddrMode) (r : BitVec 5) :
    Effect.Local (σ := Ram) (storeEffect p len (storeAddrAt p am len)
      (fun s => (Operand.reg r : Operand 8).read s)) := by
  apply P256.Proofs.Common.EffectCompose.Effect.Local.of_eq
  · intro s t h
    simp only [storeEffect, storeAddrAt, AddrMode.addr_obs h, h.read_reg]
  · intro s
    simp [storeEffect, Write.Full, Operand.Full]

@[x86_compose] theorem copy_write_reg_external (s : RamState) {n : Nat}
    (r : BitVec 5) (v : BitVec n) :
    ((Operand.reg r : Operand n).write s v).external = s.external := rfl

@[x86_compose] theorem copy_write_mem_external (s : RamState) {n : Nat}
    (a : BitVec 64) (v : BitVec n) :
    ((Operand.mem a : Operand n).write s v).external = memStore s.external a v := rfl

end P256.Proofs.Pkcs8
