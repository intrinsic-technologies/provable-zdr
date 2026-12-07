import P256.Proofs.EcdhWrapper.Peer.Result.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreAccess
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

/-- At the accepted decoder result the wrapper copies nine words from the decoded
peer into the argument slot for the ECDH routine. Each hardware iteration is paired. -/
theorem ecdh_peer_copy {h e ret state initial args f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106bc2 live) (path : Advances (returnBoundary initial) tick initial s)
    (ready : ReadyToStep s) (df : DirectionFlagUnset s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP = 0x106bc2) (src : s.regValue .rsi = stackPtr initial-128#64)
    (dst : s.regValue .rdi = stackPtr initial-336#64) (count : s.regValue .rcx = 9) :
    EcdhAt v (tick+9) 0x106bc5 live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  have pre := P256.Proofs.EcdhWrapper.Peer.Result.copy_pre raw df grow rip src dst count
  have code := programText_slice (programLoaded_codeIn loaded) 0x6bc2 [0xf3,0x48,0xa5]
    (by decide) (by decide +kernel)
  have num : (rcx.read s).toNat = 9 := by change (s.regValue .rcx).toNat = 9; rw [count]; rfl
  have loop : RepMovsqAny.ReadyRepLoop 0x48 s 9 :=
    ⟨ready.midRep,pre.df,rip ▸ code.bytesAt,rip ▸ code.low (by decide) (by decide),count,
      num ▸ pre.srcLow,num ▸ pre.dstLow,num ▸ pre.srcMem,num ▸ pre.dstMem,
      num ▸ pre.disjoint,num ▸ pre.dstTables,rip ▸ num ▸ pre.dstCode⟩
  apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp cursor .words
    (releasePC := 0x106bc2) ⟨_,rfl,rfl,rfl,rfl⟩ base path rip (count := 9) count (fun _ => loop)
    (boundary_ne_program outside (inProgram_of_textOffset 0x6bc2 (by decide)))
    (boundary_ne_program outside (inProgram_of_textOffset 0x6bc5 (by decide)))
  · intro j short
    change j < 72 at short
    change v.watch (s.regValue .rsi + BitVec.ofNat 64 j)
    rw [src]
    have mem := stack_sub_readable (len := 72) raw.stackAvailable.1 (by decide : 128 ≤ 4104) (by decide)
    have low := mem.low
    apply ScalarStore.watchFootprint fp cursor (keyResidentAtCall .ecdh v rc ep call fp)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega)]
      omega
    · apply stackBytesInside .ecdh v call (stackOfValid .ecdh valid) (offset := 128) (bytes := 72) (by decide) (by decide)
      exact ⟨j,short,rfl⟩
  · intro j short
    change Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat (s.regValue .rdi + BitVec.ofNat 64 j).toNat
    rw [dst]
    apply stackBytesInsideEntry (im := .p256) .ecdh v (stackOfValid .ecdh valid) (offset := 336) (bytes := 72) (by decide) (by decide)
    exact ⟨j,short,rfl⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
