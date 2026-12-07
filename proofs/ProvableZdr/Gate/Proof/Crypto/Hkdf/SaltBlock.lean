import ProvableZdr.Gate.Proof.Crypto.Hkdf.SaltRegister
import ProvableZdr.Gate.Proof.Crypto.Hkdf.SpillSlice

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem saltStep {h ep e ret initial a p k f g n m tick} {args : ExtractArgs}
    (v : EntryView e.after initial) (deployed : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after (11+tick) a p k)
    (index : tick < 9) (ready : KeyReady saltLive a p k) (i : StepInputs) :
    ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (inside e) a p k i t q u ∧ KeyReady saltLive t q u := by
  obtain ⟨s, _, prior, _, _, trace⟩ := extractSaltSites v call machine valid
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have marked := (here.atBlockSite prior trace index).1
  have ip : a.RIP = k.RIP := cur.fullCPU.rip
  rw [ip] at marked
  rcases SaltRegister.classified marked with move | ⟨op, atOp⟩
  · obtain ⟨x, source, registered, pos, op⟩ := registeredMove move
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached .extract args (by decide)
      v deployed endpoint call machine valid fp src prior trace.of_restrict index here registered pos
      (fun f hf => ready.flags f hf.1) (fun f hf => ready.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
      (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
      (by simp [ScalarStore.Live, op]) ready.shadow ready.kernel i
    exact ⟨t,q,u,owned,tr,qr,kr,af,pf⟩
  · exact op.physical v deployed endpoint call machine valid fp src here atOp.symm ready i

/-- The nine salt-selection instructions carry readiness from the four spills
through both conditional moves, for every schedule. -/
theorem extractSaltReady {h ep e ret initial a p k f g n m j} {args : ExtractArgs}
    (v : EntryView e.after initial) (deployed : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j a p k)
    (lo : 11 ≤ j) (hi : j ≤ 20) : KeyReady saltLive a p k := by
  apply here.blockInduction src (beginTick := 11) (endTick := 20) (fun _ => KeyReady saltLive)
    _ (fun same ready => ready.peer same) _ lo hi
  · intro a p k start
    obtain ⟨rr,pr,kr,af,pf⟩ := extractSpillsReady v machine valid fp deployed endpoint call entry src start (by decide) (by decide)
    exact ⟨rr,pr,kr,fun f _ => af f trivial,fun f _ => pf f trivial⟩
  · intro j a p k lo hi here ready i
    obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact saltStep v deployed endpoint call machine valid fp src here (by omega) ready i

/-- The first twenty extract instructions have physical row witnesses from the
original call premises, including all four immediate clears of the default salt. -/
theorem extractRowsThroughSalt {h ep e ret initial a p k j} (args : ExtractArgs)
    (v : EntryView e.after initial) (deployed : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (here : KeyReach HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j a p k)
    (bound : j < 20) (i : StepInputs) :
    ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (inside e) a p k i t q u := by
  by_cases earlier : j < 11
  · exact extractRowsThroughSpills args v deployed endpoint call entry machine valid fp here earlier i
  obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt earlier)
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v deployed endpoint call machine valid fp run
  have ready := extractSaltReady v deployed endpoint call entry machine valid fp src here (by omega) (by omega)
  obtain ⟨t,q,u,step,_⟩ := saltStep v deployed endpoint call machine valid fp src here (by omega) ready i
  exact ⟨t,q,u,step⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
