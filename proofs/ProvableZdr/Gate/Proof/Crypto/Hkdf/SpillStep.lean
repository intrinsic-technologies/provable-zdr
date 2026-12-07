import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.Proof.Crypto.Hkdf.SpillGuards
import ProvableZdr.Gate.Proof.Crypto.KeyImage

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs.Common.ExtractCaller Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Execute a reached extract spill, retaining the three ready states and
all incoming live flags for its successor. -/
theorem extractSpillStep {h ep e ret initial a p k f g n m live} {args : ExtractArgs}
    (v : EntryView e.after initial) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (reach : KeyReach HkdfBody.table
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after (7 + site.tick) a p k)
    (kernelReady : ReadyToStepAt 0 false k) (af : SameFlags live a k) (pf : SameFlags live p k) (i : StepInputs) :
    ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      a p k i t q u ∧ ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧
      SameFlags live t u ∧ SameFlags live q u := by
  let key : (operation .extract).2.image ≠ .aesGcm := by decide
  have smallValid := keyRunnerValid .extract key fp machine valid
  obtain ⟨_, _, _, _, cur⟩ := reach.cursor src
  obtain ⟨row, found, guardA, _, _⟩ := extractSpillGuards v machine valid fp reached endpoint call src member reach i
  obtain ⟨pc, _, readyA, _⟩ := (extractSpillState machine valid member).atState reach.rawAdvances.1
  have pRun := reach.rawAdvances.2
  have near {x : RamState} (m : MachineReady x) (ok : extractOp.valid x args) :
      Prelude.nearReturn64Boundary x = .ok (returnBoundary x) := by
    obtain ⟨_, hc⟩ := ok
    exact (Hkdf.Proofs.Standard.returnBoundary_valid ⟨m.1, m.2, hc⟩).1
  have sameNear := runnerRAM_boundary fp machine (stackOfValid .extract valid)
  rw [near (runnerRAM_ready v machine) smallValid, near machine valid] at sameNear
  have sameBoundary := Except.ok.inj sameNear
  rw [← sameBoundary] at pRun
  have readyP := ((extractSpillState (runnerRAM_ready v machine) smallValid member).atState pRun).2.2.1
  have ip : k.RIP = site.pc := cur.fullCPU.rip.symm.trans pc
  have measured : moveAt site.pc = true := by
    simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨x, source, registered, pos, op⟩ := registeredMove measured
  obtain ⟨other, found', raw, _, linux⟩ := extractSpillComponents machine valid member reach cur i
  cases Option.some.inj (found'.symm.trans found)
  have bound := extractSpillEntryBound v machine valid member reach cur i
  have trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? (returnBoundary initial) a 1
      (fun addr => Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
        (stackPtr e.after).toNat (stackPtr e.after).toNat addr.toNat) := by
    apply _root_.Crypto.StoreTrace.one (ws := (row.ramEffect a).writes)
    · have equalIP : a.RIP = k.RIP := cur.fullCPU.rip
      simp [BodyTable.guardedRamWrites?, equalIP, found, readyA, guardA]
    · rintro addr ⟨wr, written, hit⟩
      have member : wr.component ∈ (HkdfBody.table.evaluatedWrites k i).map Write.component := by
        rw [linux, ← raw]
        exact List.mem_map_of_mem written
      obtain ⟨w, stored, eq⟩ := List.mem_map.mp member
      exact bound w stored addr (eq ▸ hit)
  apply ScalarStore.reached (tick := 0) .extract args key v reached endpoint call machine valid fp src
    reach.rawAdvances.1 trace (by decide) reach registered (ip.trans pos)
    (fun f hf => af f hf.1) (fun f hf => pf f hf.1) _ _ _ readyP kernelReady i
  · simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]
  · simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]
  · simp [ScalarStore.Live, op]

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
