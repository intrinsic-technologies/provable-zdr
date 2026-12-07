import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerCall
import ProvableZdr.Gate.CryptoBridge.Walk.StackArguments

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Apply the serializer at its pushed entry. All 72 external input bytes and
both writable regions are justified by the wrapper's measured stack layout. -/
theorem sec1_serialized {h e ret state initial input f g n m tick s point} (serializer : SerializerRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : Sec1At v tick 0x10184b) (path : Advances (returnBoundary initial) tick initial s)
    (st : ReturnState initial s) (ip : s.RIP = 0x10184b)
    (affine : P256.Proofs.Sec1.AffineAt s (stackPtr initial - 224) point) :
    ∃ fuel final, Advances (returnBoundary initial) fuel initial final ∧ ReturnState initial final ∧
      Sec1At v fuel 0x101870 (fun _ => False) ∧ final.RIP = 0x101870 ∧
      (MemoryRegion.mk (stackPtr initial - 232).toNat 65).HasBytes final.external
        (P256.Proofs.Sec1Serialize.encodedPoint point) ∧
      final.regValue .rbx = s.regValue .rbx ∧ final.regValue .r14 = s.regValue .r14 := by
  obtain ⟨t,u,toU,stT,called,affU,zero,rbx,r14,atU⟩ :=
    sec1_serializer_call v rc ep call machine valid fp src base path st ip affine
  have stack := stackOfValid .sec1 valid
  have reads : v.Covers (registerRegion u .rsi 72) :=
    stackArgumentCovers .sec1 v rc ep call stack fp src called.input (by decide) (by decide)
  have writes (a : Nat) (hit : (registerRegion u .rdi 65).Contains a ∨ (Stack.region u 328).Contains a) :
      Sec1.inside e a := by
    rcases hit with dst | tmp
    · exact stackArgumentInside .sec1 v call stack called.output (by decide) (by decide) dst
    · exact nestedStackInsideEntry .sec1 v stack called.rsp (by decide) (by decide) tmp
  obtain ⟨n,final,ran,result,post,atFinal⟩ := serializer point .sec1 rfl input v rc ep call machine valid fp src
    toU (nestedEntry atU) ⟨called.pre,affU,zero⟩ (by intro r hr; simpa using (List.mem_singleton.mp hr) ▸ reads) writes
  obtain ⟨stF,ipF,regs⟩ := Success.returned valid.choose_spec stT called result (by decide)
  have bytes := post.2
  change (MemoryRegion.mk (u.regValue .rdi).toNat 65).HasBytes _ _ at bytes
  rw [called.output] at bytes
  rw [called.ret] at atFinal
  exact ⟨_, final,toU.trans ran,stF,atFinal,ipF,bytes,
    (regs .rbx (by simp)).trans rbx,(regs .r14 (by simp)).trans r14⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
