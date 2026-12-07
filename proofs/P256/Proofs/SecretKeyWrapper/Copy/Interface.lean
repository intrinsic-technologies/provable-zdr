import P256.Proofs.Program.Code
import P256.Proofs.Program.Memory
import P256.Proofs.Common.Instructions.CrossPageStore

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions

structure CopyPre (input : ByteArray) (s : RamState) : Prop where
  rip : s.RIP = 0x101a60
  sourceBounded : (registerRegion s .rsi 32).Bounded
  sourceBytes : (registerRegion s .rsi 32).HasBytes s.external input
  writable : CrossPageStore.Writable s ((stackPtr s + 72)) 32
  apart : RangeApart ((stackPtr s + 72)) 32 (s.regValue .rsi) 32
  avoids : (MemoryRegion.mk ((stackPtr s + 72)).toNat 32).Avoids
    (fun a => InProgram a ∨ InPageTables a)

def copyComponents (s : RamState) : List Component :=
  [.reg 0, .reg 1, .reg 2, .rip, .mem ((stackPtr s + 72)) 32]

structure CopyResult [Bindings] (boundary : ReturnBoundary) (input : ByteArray)
    (s t : RamState) : Prop where
  execution : ∃ fuel, Advances boundary fuel s t
  ready : ReadyToStep t
  loaded : ProgramLoaded t
  rip : t.RIP = 0x101a9a
  rsp : stackPtr t = stackPtr s
  agrees : AgreesExcept (copyComponents s) s t
  bytes : (MemoryRegion.mk ((stackPtr s + 72)).toNat 32).HasBytes t.external input
  allocated : ∀ a : BitVec 64, (s.external[a]?).isSome → (t.external[a]?).isSome

end P256.Proofs.SecretKeyWrapper
