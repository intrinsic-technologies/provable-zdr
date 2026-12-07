import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorCertificate
import ProvableZdr.Gate.Proof.Crypto.BridgeEntry
import ProvableZdr.Gate.Proof.Crypto.CalleeSaved

universe v

namespace ProvableZdr.Gate.CryptoBridge
open Proof Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Prelude
attribute [local instance] bodyBindings

/-- Per-cursor observations of a singleton PID 1 invocation, shared by all
images and by ordinary and mid-REP positions. -/
structure CursorObservation (im : CryptoImage) (watch : BitVec 64 → Prop) (r : RamState) (k : KernelState) : Prop where
  form : ∃ bytes, im.text.Site r.RIP.toNat bytes ∧ HoldsBytes r.external r.RIP.toNat bytes
  cpu : Ascon.AtCPU watch r k
  current : k.external.current = some pid1
  user : ∃ ref, k.external.userExecution? pid1 = some ref
  fetch : ∀ {bytes}, im.text.Site r.RIP.toNat bytes → CodeIn (codeRange k.RIP bytes) k

theorem site_ne_continuation {im e ret} (call : CryptoCall im e ret) {pc bytes}
    (site : im.text.Site pc bytes) : pc ≠ ret := by
  have bounds : ReleasePC.cryptoCalls.all (fun row =>
      decide (0x400000 ≤ row.2.2 ∧ row.2.2 < 0x408000)) = true := by decide +kernel
  have low : 0x400000 ≤ ret ∧ ret < 0x408000 := of_decide_eq_true (List.all_eq_true.mp bounds _ call.call)
  have ranges : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
    cases im <;> decide +kernel
  obtain ⟨off,bound,addr,_,_⟩ := site
  omega

/-- Assemble the selected invocation for any image and linked body table.
Both the run-to-return certificate and the owned frame use the same cursor
steps and the table's actual evaluated write list. -/
theorem BodyTable.certifiedInvocationFramed {im : CryptoImage} (table : BodyTable im.text)
    {e : Spec.Gate.Edge} {ret fuel r f} (w : Wrapper) (args : (Crypto.operation w).1)
    (view : Crypto.EntryView e.after r) (call : CryptoCall im e ret)
    (image : w.text = im.text) (entry : e.after.RIP.toNat = w.text.base + w.offset)
    (ready : Crypto.MachineReady r) (valid : (Crypto.operation w).2.valid r args)
    (footprint : Crypto.Footprint view im) (run : UniqueExecution r fuel f)
    {C : Type v} (atCursor : C → RamState → KernelState → Prop)
    (start : ∃ c, atCursor c r e.after)
    (observes : ∀ {c t k}, atCursor c t k → CursorObservation im view.watch t k)
    (other : ∀ {c t k d u es}, atCursor c t k → (∀ i, d = .run i → k.external.current ≠ some pid1) →
      Engine.step Machine.Profile.platform k d = .next u es → ∃ c', atCursor c' t u)
    (inside : Nat → Prop)
    (subset : ∀ a, inside a → w.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.after .rsp) a)
    (owned : ∀ {c t k}, atCursor c t k → ∀ i, ∃ t' u, BodyTable.CursorStep table pid1 (returnBoundary r)
      inside
      view.watch (fun t k => ∃ c', atCursor c' t k) t t' k u i)
    (kernelReady : ∀ {c t k}, atCursor c t k → _root_.X86Proofs.ReadyToStepCore k) :
    ∃ c : CertifiedInvocation im e ret, c.ram = r ∧ c.writes = table.evaluatedWrites ∧
      c.fuel = fuel ∧ c.final = f ∧ c.watch = view.watch ∧
      ∀ {t k i u}, c.live t k → Ordinary pid1 k i u → FootprintFrame (c.writes k i) inside k u := by
  obtain ⟨near,pc,sp,path⟩ := Crypto.entryPath call view w args ready valid footprint run
  let forms (t : RamState) := ∃ bytes, im.text.Site t.RIP.toNat bytes ∧ HoldsBytes t.external t.RIP.toNat bytes
  obtain ⟨cert,frame⟩ := table.cursorCertificate (b := returnBoundary r) (allow := fun _ _ _ => True)
    (forms := forms) atCursor (fun live _ => (observes live).form)
    (fun live peer step _ => other live peer step) (fun live _ i => owned live i)
  have caller {a} (hit : inside a) : w.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.before .rsp) a := by
    rcases subset a hit with out | stack | arena
    · exact Or.inl out
    · have sp : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
      exact Or.inr (Or.inl ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (by omega)⟩)
    · exact Or.inr (Or.inr arena)
  let inv : CertifiedInvocation im e ret := {
    boundary := returnBoundary r, ram := r, final := f, fuel := fuel, watch := view.watch, forms := forms
    live := fun t k => ∃ c, atCursor c t k
    watchesReturn := by
      intro i hi
      have tracked := footprint.returnSlot ⟨i,hi⟩
      simpa [Stack.returnSlot, view.registers, BitVec.ofNat_add] using tracked
    watchesOutput := fun i hi => footprint.output ⟨i,hi⟩
    nearReturn := near, returnPC := pc, returnSP := sp, path := path, entry := start, cert := cert
    formBytes := id
    active := fun ⟨_,h⟩ _ => ⟨(observes h).cpu,(observes h).user⟩
    fetch := fun ⟨_,h⟩ _ => (observes h).fetch
    parked := fun ⟨_,h⟩ away => False.elim (away (observes h).current)
    inside := by
      rintro t k ⟨_,h⟩ _ ⟨ip,_⟩
      obtain ⟨_,site,_⟩ := (observes h).form
      exact site_ne_continuation call site ((congrArg BitVec.toNat ((observes h).cpu.rip.trans ip)).trans pc)
    wrapper := w, wrapperImage := image, wrapperEntry := entry, writes := table.evaluatedWrites
    ownFrame := fun live step => {
      tables := (frame live step).tables
      exactMem := (frame live step).exactMem
      addresses := fun wr mem a hit => caller ((frame live step).addresses wr mem a hit)
      bytes := fun a away => (frame live step).bytes a (fun hit => away (caller hit)) }
    calleeSaved := Crypto.savedOfRun w args ready valid run
    entryFrame := fun live step => {
      tables := (frame live step).tables
      exactMem := (frame live step).exactMem
      addresses := fun wr mem a hit => subset _ ((frame live step).addresses wr mem a hit)
      bytes := fun a away => (frame live step).bytes a (fun hit => away (subset _ hit)) }
    ready := fun ⟨_,h⟩ _ _ => kernelReady h }
  exact ⟨inv,rfl,rfl,rfl,rfl,rfl,frame⟩

theorem BodyTable.certifiedInvocation {im : CryptoImage} (table : BodyTable im.text)
    {e : Spec.Gate.Edge} {ret fuel r f} (w : Wrapper) (args : (Crypto.operation w).1)
    (view : Crypto.EntryView e.after r) (call : CryptoCall im e ret)
    (image : w.text = im.text) (entry : e.after.RIP.toNat = w.text.base + w.offset)
    (ready : Crypto.MachineReady r) (valid : (Crypto.operation w).2.valid r args)
    (footprint : Crypto.Footprint view im) (run : UniqueExecution r fuel f)
    {C : Type v} (atCursor : C → RamState → KernelState → Prop)
    (start : ∃ c, atCursor c r e.after)
    (observes : ∀ {c t k}, atCursor c t k → CursorObservation im view.watch t k)
    (other : ∀ {c t k d u es}, atCursor c t k → (∀ i, d = .run i → k.external.current ≠ some pid1) →
      Engine.step Machine.Profile.platform k d = .next u es → ∃ c', atCursor c' t u)
    (owned : ∀ {c t k}, atCursor c t k → ∀ i, ∃ t' u, BodyTable.CursorStep table pid1 (returnBoundary r)
      (w.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.after .rsp))
      view.watch (fun t k => ∃ c', atCursor c' t k) t t' k u i)
    (kernelReady : ∀ {c t k}, atCursor c t k → _root_.X86Proofs.ReadyToStepCore k) :
    ∃ c : CertifiedInvocation im e ret, c.ram = r ∧ c.writes = table.evaluatedWrites ∧
      c.fuel = fuel ∧ c.final = f ∧ c.watch = view.watch := by
  obtain ⟨c,ram,writes,fuelEq,finalEq,watch,_⟩ :=
    table.certifiedInvocationFramed w args view call image entry ready valid footprint run atCursor
      start observes other _ (fun _ hit => hit) owned kernelReady
  exact ⟨c,ram,writes,fuelEq,finalEq,watch⟩

end ProvableZdr.Gate.CryptoBridge
