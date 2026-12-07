import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Memcpy
import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites
import P256.Proofs.Sec1.Wrapper.Success.Tail.Copy
import P256.Proofs.Sec1.Wrapper.Success.Tail.Prepare
import P256.Proofs.Sec1.Wrapper.Success.Tail.State

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

theorem Sec1.outputInside {e initial input x y off len a} (v : EntryView e.after initial)
    (valid : sec1Op.valid initial input) (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (bound : off + len ≤ 73) (hit : (Component.mem (initial.regValue .rcx + BitVec.ofNat 64 off) len).Covers a) :
    Sec1.inside e a.toNat := by
  have contains := Success.Tail.output_contains valid.choose_spec model bound hit
  rw [Success.Tail.output_region_eq model] at contains
  change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat + 73 at contains
  have cap := Success.Tail.output_capacity valid.choose_spec model
  apply Or.inl
  change (e.after.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat
  rw [← v.registers .rcx,← v.registers .r8]
  omega

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
theorem sec1_tail_copy {tick s x y} (base : Sec1At v tick 0x1018cd)
    (path : Advances (returnBoundary initial) tick initial s) (st : ReturnState initial s)
    (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (ip : s.RIP = 0x1018cd) (source : s.regValue .rsi = stackPtr initial - 232)
    (destination : s.regValue .rdi = initial.regValue .rcx + 8) (count : s.regValue .rdx = 65) :
    ∃ fuel t, Advances (returnBoundary initial) fuel initial t ∧ Sec1At v fuel 0x1018d3 ∧
      ReturnState initial t ∧ t.RIP = 0x1018d3 ∧ AgreesExcept (Success.Tail.copyChanges initial) s t := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have stack := stackOfValid .sec1 valid
  have pages := fun a hs hp => call_stack_avoids raw a hs (Or.inr hp)
  obtain ⟨a,one,eff,pre,si,di,countA,agA⟩ := Success.Tail.copy_entry raw model st
    (outer_boundary raw machine.2 machine.1) ip source destination count
  have push : pushAddr s = stackPtr initial - 240 := by rw [pushAddr,st.rsp,BitVec.sub_sub]; rfl
  have entry : Sec1At v (tick+1) 0x11c930 := by
    apply base.advance src
    intro r p k here i
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    subst r
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have write := stack_sub_writable8 stack pages (offset := 240) (by decide) (by decide)
    have mem := writable_of_grow write (fun a => (here.backed a).1)
    have data : DataWritable s (pushAddr s) 8 := push ▸ ⟨mem.low,mem.mem,mem.tables⟩
    obtain ⟨row,word,_⟩ := IndirectCall.p256_checked (s := ⟨0x1018cd,0x102c25,0x11c930⟩) (by decide)
    obtain ⟨t,q,u,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans (base.rip here)) word (base.paired.2 here) data
      (fun a hit => stackBytesInsideEntry (im := .p256) .sec1 v stack (offset := 240) (bytes := 8) (by decide) (by decide) (push ▸ hit)) i
    exact ⟨t,q,u,owned,ready,ip⟩
  have asp : stackPtr a = stackPtr initial - 240 := by
    have eq := congrArg (fun x : BitVec 64 => x-8) (callEffect_stack eff).2
    rw [BitVec.add_sub_cancel,st.rsp,BitVec.sub_sub] at eq
    exact eq
  have read (j : Nat) (hj : j < 65) : v.watch (a.regValue .rsi + BitVec.ofNat 64 j) := by
    rw [si]
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .sec1 v rc ep call fp)
    · have low := (stack_sub_readable stack (offset := 232) (len := 65) (by decide) (by decide)).low
      change (stackPtr initial - 232).toNat + 65 ≤ 2^32 at low
      have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [small]; omega),small]
      omega
    · exact stackBytesInside .sec1 v call stack (offset := 232) (bytes := 65) (by decide) (by decide) ⟨j,hj,rfl⟩
  obtain ⟨t,ran,res,atRet,_,agCopy⟩ := Sec1.memcpy v rc ep call machine valid fp src entry (path.trans one) pre
    countA (by decide) (depth := 232) asp (by decide) read (by
      intro j hj
      rw [di]
      exact Sec1.outputInside v valid model (off := 8) (len := 65) (by decide) ⟨j,hj,rfl⟩)
  have ag : AgreesExcept (Success.Tail.copyChanges initial) s t := (agA.trans agCopy).mono
    (by simp [Success.Tail.copyChanges,Copy.copyComponents,Copy.registerComponents,di])
  have toPC := (callEffect_stack eff).1
  change (returnBoundary a).rip = 0x1018d3 at toPC
  rw [toPC] at atRet
  have stT := Success.Tail.state_after_write raw model st (readyToStep res.machine res.bindingsSupported) res.loaded
    ((res.rsp.trans (callEffect_stack eff).2).trans st.rsp)
    (ag.mono (by simp [Success.Tail.tailChanges,Success.Tail.copyChanges]))
  exact ⟨_,t,(path.trans one).trans ran,atRet,stT,res.rip.trans toPC,ag⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
