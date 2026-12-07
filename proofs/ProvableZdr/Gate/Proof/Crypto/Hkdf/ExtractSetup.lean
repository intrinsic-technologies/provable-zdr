import ProvableZdr.Gate.Proof.Crypto.Hkdf.SaltBlock
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The last LEA before the key CALL uses the extract wrapper's output slot
at RSP+120. It preserves all five live flags at tick 21. -/
theorem extractSetupPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 21 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  refine PairedPrefix.extend src (first := 20) ?_ (by decide) ?_
  · refine ⟨fun here hi i => extractRowsThroughSalt args v dep ep call entry machine valid fp here hi i, ?_⟩
    intro r p k here
    exact extractSaltReady v dep ep call entry machine valid fp src here (by decide) (by decide)
  · intro j r p k here lo hi ready i
    obtain rfl : j = 20 := by omega
    obtain ⟨s,t,first,setup,effect,_⟩ := extractSaltSites v call machine valid
    have site : t.RIP = 0x2000148d := effect.rip
    have path : Advances (returnBoundary initial) 20 initial t := first.trans setup
    have reached : r.RIP = 0x2000148d :=
      (_root_.Crypto.RawPrefix.atState (show _root_.Crypto.RawPrefix (returnBoundary initial) initial 20
        (fun a => a.RIP = 0x2000148d) from ⟨_,path,site⟩) here.rawAdvances.1)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have row : (GuardOp.assign 0x20001492 7 (fun g => g 4 + 120)).Registered HkdfBody.table 0x2000148d :=
      GuardOp.register rfl trivial rfl rfl
    exact GuardOp.reached (w := .extract) (by decide) v dep ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans reached) ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
