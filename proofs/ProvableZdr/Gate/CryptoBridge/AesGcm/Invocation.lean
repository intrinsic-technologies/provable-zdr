import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorOwned

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Prelude Proof Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A live cursor position is ready to step: an ordinary position from its kernel readiness, a
mid-REP position from its mid-REP readiness. -/
theorem CursorLive.readyCore {a r k} (h : CursorLive a r k) : _root_.X86Proofs.ReadyToStepCore k := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  letI := LinuxUser.Attempt.translation false
  letI := LinuxUser.Attempt.delivery
  letI := LinuxUserProofs.memoryModel 0 false
  cases h with
  | regular _ _ ready _ => exact _root_.X86Proofs.ReadyToStep.readyToStepCore ready
  | repeating _ c => exact _root_.X86Proofs.ReadyMidRep.readyToStepCore c.ready

/-- The selected AES invocation, with the decoded write function at every
ordinary instruction, REP iteration, and returning edge. -/
theorem invocationWithEntryFrame (w : Wrapper) (args : (Crypto.operation w).1) {h} {e : Edge} {ret state}
    (r : RamState) (v : Crypto.EntryView e.after r) (image : (Crypto.operation w).2.image = .aesGcm)
    (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .aesGcm e ret) (entry : e.after.RIP.toNat = (Crypto.operation w).2.entry)
    (observed : (Crypto.operation w).2.observed e.after args) (ready : Crypto.MachineReady r)
    (valid : (Crypto.operation w).2.valid r args) (fp : Crypto.Footprint v .aesGcm)
    {fuel f} (run : UniqueExecution r fuel f) :
    ∃ c : CertifiedInvocation .aesGcm e ret, c.ram = r ∧ c.writes = AesGcmBody.table.evaluatedWrites ∧
      c.fuel = fuel ∧ c.final = f ∧ c.watch = v.watch ∧
      ∀ {t k i u}, c.live t k → Ordinary pid1 k i u → FootprintFrame (c.writes k i)
        (w.writeFootprint (CryptoImage.aesGcm.output e.after) (reg e.after .rsp) (reg e.after .rsp)) k u := by
  obtain ⟨out,exec,back⟩ := watched_boundary_execution w v fp args image entry observed valid
  have pc := (Crypto.entryPath call v w args ready valid fp run).2.1
  let a : CursorInput := ⟨w,e,ret,r,v,args,image,call,entry,observed,valid,fp,out,exec,back,pc⟩
  obtain ⟨cursor⟩ := a.start
  have live : CursorLive a r e.after := .regular (.entry a reached ep)
    (ReadyToStep.of_supported ready.2 ready.1.smrr ready.1.memoryType
      (DecoderFeatures.of_supported ready.2 ready.1.leadingZeroCount))
    (Crypto.deploymentAtCall reached ep call).ready cursor
  have text : w.text = CryptoImage.aesGcm.text := by
    cases w <;> first | contradiction | rfl
  have address : e.after.RIP.toNat = w.text.base + w.offset := by
    cases w <;> first | contradiction | exact entry
  refine BodyTable.certifiedInvocationFramed (im := .aesGcm) AesGcmBody.table w args v call text address ready valid fp run
    (fun (_ : Unit) t k => CursorLive a t k) ⟨(), live⟩ ?_ ?_ a.inside ?_ ?_ ?_
  · exact fun h => h.observation
  · exact fun h other step => ⟨(),h.peer other step⟩
  · exact fun _ hit => hit
  · intro _ t k h i
    obtain ⟨next,u,s⟩ := h.owned i
    exact ⟨next,u,{s with continueInside := fun inside => ⟨(),s.continueInside inside⟩}⟩
  · exact fun h => h.readyCore

theorem invocation (w : Wrapper) (args : (Crypto.operation w).1) {h} {e : Edge} {ret state}
    (r : RamState) (v : Crypto.EntryView e.after r) (image : (Crypto.operation w).2.image = .aesGcm)
    (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .aesGcm e ret) (entry : e.after.RIP.toNat = (Crypto.operation w).2.entry)
    (observed : (Crypto.operation w).2.observed e.after args) (ready : Crypto.MachineReady r)
    (valid : (Crypto.operation w).2.valid r args) (fp : Crypto.Footprint v .aesGcm)
    {fuel f} (run : UniqueExecution r fuel f) :
    ∃ c : CertifiedInvocation .aesGcm e ret, c.ram = r ∧ c.writes = AesGcmBody.table.evaluatedWrites ∧
      c.fuel = fuel ∧ c.final = f ∧ c.watch = v.watch := by
  obtain ⟨c,ram,writes,fuelEq,finalEq,watch,_⟩ :=
    invocationWithEntryFrame w args r v image reached ep call entry observed ready valid fp run
  exact ⟨c,ram,writes,fuelEq,finalEq,watch⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
