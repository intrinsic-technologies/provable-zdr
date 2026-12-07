import ProvableZdr.Gate.Proof.Crypto.Hkdf.SpillStep
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs.Common.ExtractCaller Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem spillTick {j : Nat} (lo : 7 ≤ j) (hi : j < 11) :
    ∃ site ∈ Spill.standardSpills, j = 7 + site.tick := by
  have pick (i : Fin 4) : ∃ site ∈ Spill.standardSpills, 7+i.val = 7+site.tick := by
    refine ⟨Spill.standardSpills[i.val]'(by exact i.isLt), List.getElem_mem .., ?_⟩
    have eq : ∀ t : Fin 4, (Spill.standardSpills[t.val]'(by exact t.isLt)).tick = t.val := by decide
    rw [eq]
  obtain ⟨site, hit, time⟩ := pick ⟨j-7, by omega⟩
  exact ⟨site, hit, by simpa only [show 7 + (j-7) = j by omega] using time⟩

/-- Both raw machines and PID 1 are ready with matching status flags at each
spill boundary, including the entry to salt selection at tick eleven. -/
theorem extractSpillsReady {h ep e ret initial a p k f g n m j} {args : ExtractArgs}
    (v : EntryView e.after initial) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (reach : KeyReach HkdfBody.table
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after j a p k) (lo : 7 ≤ j) (hi : j ≤ 11) :
    ReadyToStep a ∧ ReadyToStep p ∧ ReadyToStepAt 0 false k ∧
      SameFlags (fun _ => True) a k ∧ SameFlags (fun _ => True) p k := by
  let key : (operation .extract).2.image ≠ .aesGcm := by decide
  have live : KeyReady (fun _ => True) a p k := by
    apply reach.blockInduction src (beginTick := 7) (endTick := 11)
      (fun _ => KeyReady (fun _ => True)) _ (fun same rd => rd.peer same) _ lo hi
    · intro a p k here
      exact here.readyAfterAllocation .extract args key v reached endpoint call entry machine valid fp src
    · intro tick a p k lower upper here rd i
      obtain ⟨site, mem, time⟩ := spillTick lower upper
      obtain ⟨t, q, u, owned, rr, pr, kr, af, pf⟩ := extractSpillStep v machine valid fp
        reached endpoint call src mem (time ▸ here) rd.kernel rd.flags rd.shadowFlags i
      exact ⟨t, q, u, owned, rr, pr, kr, af, pf⟩
  exact ⟨live.ram, live.shadow, live.kernel, live.flags, live.shadowFlags⟩

/-- On every peer schedule the extract invocation has a physical row witness
through all six saves, the allocation, and its four argument spills. -/
theorem extractRowsThroughSpills {h ep e ret initial a p k j} (args : ExtractArgs)
    (v : EntryView e.after initial) (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (reach : KeyReach HkdfBody.table
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after j a p k) (bound : j < 11) (i : StepInputs) :
    ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      a p k i t q u := by
  let key : (operation .extract).2.image ≠ .aesGcm := by decide
  by_cases before : j < 6
  · exact keySaveRows .extract args key v reached endpoint call entry machine valid fp reach before i
  obtain ⟨_, _, run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .extract args key v reached endpoint call machine valid fp run
  by_cases atSub : j = 6
  · subst j
    obtain ⟨_, _, _, _, cur⟩ := reach.cursor src
    obtain ⟨t,q,u,owned,_⟩ := reachedAllocation .extract args key v reached endpoint call entry machine valid fp reach cur i
    exact ⟨t,q,u,owned⟩
  obtain ⟨site, mem, time⟩ := spillTick (by omega : 7 ≤ j) bound
  have rd := (extractSpillsReady v machine valid fp reached endpoint call entry src reach (by omega) (Nat.le_of_lt bound)).2.2.1
  obtain ⟨t,q,u,owned,_⟩ := extractSpillStep (live := fun _ => False) v machine valid fp reached endpoint call src mem
    (time ▸ reach) rd (fun _ h => h.elim) (fun _ h => h.elim) i
  exact ⟨t,q,u,owned⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
