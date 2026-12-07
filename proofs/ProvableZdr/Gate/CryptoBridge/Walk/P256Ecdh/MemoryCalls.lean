import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeCopyRows

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Resolve a measured RIP-relative CALL at the ECDH stack location and push its return word. -/
theorem ecdh_indirect_call {tick depth live} (site : IndirectCall.Site)
    (member : site ∈ IndirectCall.p256Sites)
    (base : EcdhLocated v tick live site.pc depth) (fits : depth+8 ≤ 4104) (aligned : depth%8=0) :
    EcdhAt v (tick+1) site.target live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have stack := stackOfValid .ecdh valid
  have pages : (Stack.region initial 4104).Avoids InPageTables :=
    fun a hit bad => call_stack_avoids valid.choose_spec a hit (.inr bad)
  have before : EcdhAt v tick site.pc live := ⟨base.paired,fun here => (base.position here).1⟩
  obtain ⟨row,word,_⟩ := IndirectCall.p256_checked member
  apply before.advance src
  intro r p k here i
  obtain ⟨ip,rsp⟩ := base.position here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have addr : pushAddr r = stackPtr initial-BitVec.ofNat 64 (depth+8) := by
    rw [pushAddr,rsp,BitVec.sub_sub,BitVec.ofNat_add]
    rfl
  have initialWrite := stack_sub_writable8 stack pages (offset := depth+8) fits (by omega)
  have readable := writable_of_grow initialWrite (fun a => (here.backed a).1)
  have write : DataWritable r (pushAddr r) 8 := addr ▸ ⟨readable.low,readable.mem,readable.tables⟩
  obtain ⟨t,q,u,owned,ready,next,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans ip) word (before.paired.2 here) write
    (fun a hit => stackBytesInsideEntry (im := .p256) .ecdh v stack (offset := depth+8) (bytes := 8)
      fits (by omega) (addr ▸ hit)) i
  exact ⟨t,q,u,owned,ready,next⟩

include v rc ep call machine valid fp src in
/-- At a 65-byte SEC1 input the caller still runs its padding setup and enters memset with length zero. -/
theorem ecdh_padding_entry {tick s live} (base : EcdhAt v tick 0x106a04 live)
    (path : Advances (returnBoundary initial) (tick+8) initial s)
    (ip : s.RIP = 0x106a23) (sp : stackPtr s = stackPtr initial-504) :
    EcdhAt v (tick+9) 0x11c810 copyDeadFlags := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have a1 : EcdhAt v (tick+1) 0x106a09 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a2 : EcdhAt v (tick+2) 0x106a0c copyDeadFlags := a1.step key v rc ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a3 : EcdhAt v (tick+3) 0x106a0e copyDeadFlags := a2.step key v rc ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a4 : EcdhAt v (tick+4) 0x106a12 GuardOp.live := a3.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have a5 : EcdhAt v (tick+5) 0x106a16 GuardOp.live := a4.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 2 0) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have a6 : EcdhAt v (tick+6) 0x106a1a GuardOp.live := a5.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a7 : EcdhAt v (tick+7) 0x106a21 copyDeadFlags := a6.step key v rc ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a8 : EcdhAt v (tick+8) 0x106a23 copyDeadFlags := a7.step key v rc ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  exact ecdh_indirect_call v rc ep call machine valid fp src ⟨0x106a23,0xfdb27,0x11c810⟩ (by decide)
    (ecdh_locate v a8 path ip (depth := 504) sp) (by decide) (by decide)

include v rc ep call machine valid fp src in
/-- Load the 65-byte peer copy's arguments and resolve the memcpy entry from the read-only slot. -/
theorem ecdh_peer_memcpy_entry {tick s live} (base : EcdhAt v tick 0x106a29 live)
    (path : Advances (returnBoundary initial) (tick+3) initial s)
    (ip : s.RIP = 0x106a37) (sp : stackPtr s = stackPtr initial-504) : EcdhAt v (tick+4) 0x11c930 live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have a1 : EcdhAt v (tick+1) 0x106a31 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a2 : EcdhAt v (tick+2) 0x106a34 live := a1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a3 : EcdhAt v (tick+3) 0x106a37 live := a2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ecdh_indirect_call v rc ep call machine valid fp src ⟨0x106a37,0xfdabb,0x11c930⟩ (by decide)
    (ecdh_locate v a3 path ip (depth := 504) sp) (by decide) (by decide)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
