import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites
import P256.Proofs.Sec1.Decode.Prepare.Prefix.Call

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Decode.Prepare P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Both indirect memory calls use the same stack slot 560 bytes below
the outer wrapper's original RSP. The call target is its measured GOT word. -/
theorem decoderMemoryCall {h e ret state initial input f g n m j s t live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (copy : Bool) (base : Sec1At v j (memoryCall copy) live) (path : Advances (returnBoundary initial) j initial t)
    (decoder : DecoderEntry initial s input (returnBoundary initial)) (frame : Decode.Frame s t) :
    Sec1At v (j+1) (memoryTarget copy) live := by
  let disp : BitVec 32 := if copy then 0xf5f97 else 0xf5ffe
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have checked : (IndirectCall.Site.mk (memoryCall copy) disp (memoryTarget copy)).Checked table .p256 := by
    apply IndirectCall.p256_checked
    cases copy <;> decide
  obtain ⟨row,word,_⟩ := checked
  have stack := stackOfValid .sec1 valid
  have push : pushAddr t = stackPtr initial - 560 := by
    rw [push_address frame,decoder.rsp,BitVec.sub_sub]; rfl
  apply base.advance src
  intro r p k here i
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst r
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have write := stack_sub_writable8 stack (fun a ha ht => call_stack_avoids valid.choose_spec a ha (.inr ht))
    (offset := 560) (by decide) (by decide)
  have mem := writable_of_grow write (fun a => (here.backed a).1)
  have data : DataWritable t (pushAddr t) 8 := push ▸ ⟨mem.low,mem.mem,mem.tables⟩
  obtain ⟨u,q,z,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (base.rip here)) word (base.paired.2 here) data
    (fun a hit => stackBytesInsideEntry (im := .p256) .sec1 v stack (offset := 560) (bytes := 8) (by decide) (by decide) (push ▸ hit)) i
  exact ⟨u,q,z,owned,ready,ip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
