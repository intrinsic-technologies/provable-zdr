import ProvableZdr.Gate.Contracts.Wire.MainStoreGuards

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Contracts.Wire

/-- A word store reached with writable memory satisfies its complete instruction
guard, including every socket view and every choice of next-step inputs. -/
theorem MainRipStore.gate_of_writable (dst : MainRipStore) {u : KernelState} {i : StepInputs}
    (pc : u.RIP = dst.pc) (next : ReadyToStepAt i.tsc i.pageFaultPresent u)
    (writable : Writable Img.code u.external dst.address (dst.width / 8)) :
    Control.GateInstruction u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := next.midRep
  refine ⟨⟨dst.location,pc ▸ dst.located,?_⟩,fun _ => mid.of_inputs,?_⟩
  · intro v view j
    have vp : v.RIP = dst.pc := view.rip.trans pc
    rw [vp]
    exact dst.guard_at (t := attemptState v j.bits) vp ((view.writable _ _ _).mpr writable)
  · intro repeated
    rw [next.ready.repeatClear] at repeated
    contradiction

/-- Compose a measured store with control at its literal destination. -/
theorem MainRipStore.at_destination (src : MainRipStore) {dst : BitVec 64} {h s w}
    (inv : Invariant installed h s w) (hist : h ≠ []) (active : gateUser s)
    (pc : s.RIP = src.pc) (i : StepInputs)
    (adjacent : src.pc + BitVec.ofNat 64 src.bytes.length = dst)
    (off : OutsideCuts dst.toNat)
    (gateAt : ∀ u, u.RIP = dst → ReadyToStepAt i.tsc i.pageFaultPresent u →
      u.external = (applyWrites s (writesAt src.pc (attemptState s i.bits) src.location.body)).external →
      Control.GateInstruction u)
    (main : Successor.MainInterior dst.toNat)
    (noOwner : ∀ u, gateUser u → u.RIP = dst → enterSite u = none)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    Quiet h s w (.run i) := by
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by cases src <;> decide)) (pc ▸ (by cases src <;> decide))
  have ready := gate.ready (pc ▸ (by cases src <;> decide)) i
  have textIn : ∀ x ∈ codeRange src.pc src.bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) (src.pc.toNat - 0x400000) src.bytes.length
    all_goals cases src <;> decide +kernel
  have code : CodeIn (codeRange s.RIP src.bytes) s := pc ▸ machine.fetch active textIn
  obtain ⟨atPC,low⟩ := codeAt_of_codeIn code (by cases src <;> decide) (by cases src <;> decide)
  have allow := refusal_of_codeAt s _ (by cases src <;> decide : refusalFree src.bytes = true) atPC low
  obtain ⟨loc,found,guards⟩ := gate.location
  rw [pc,src.located] at found
  cases Option.some.inj found
  have pre := src.pre_of_guards (pc ▸ guards i)
  obtain ⟨cert,exactWrites⟩ := src.encoding i.tsc i.pageFaultPresent
  apply ordinary_run inv hist active i ready cert exactWrites textIn pre allow
  intro u next held frame
  have upc := (held.rip.trans (src.advance _)).trans adjacent
  have ext := frame
  rw [src.writes] at ext
  have destination := gateAt u upc next ext
  obtain ⟨_,store⟩ := held.agrees.grow
  have user : gateUser u := by rw [gateUser,store]; exact active
  refine ⟨destination,upc ▸ off,.store ?_ ?_⟩
  · exact src.readback i inv active pc (by rwa [pc]) beforePause
  · exact StoreTarget.of_main user (upc ▸ main) (noOwner _ user upc)

/-- An adjacent pair of measured stores composes with ordinary_run. -/
theorem MainRipStore.chain (src dst : MainRipStore) {h s w}
    (inv : Invariant installed h s w) (hist : h ≠ []) (active : gateUser s)
    (pc : s.RIP = src.pc) (i : StepInputs)
    (adjacent : src.pc + BitVec.ofNat 64 src.bytes.length = dst.pc)
    (main : Successor.MainInterior dst.pc.toNat)
    (noOwner : ∀ u, gateUser u → u.RIP = dst.pc → enterSite u = none)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    Quiet h s w (.run i) := by
  apply src.at_destination inv hist active pc i adjacent (by cases dst <;> decide) _ main noOwner beforePause
  intro u upc next ext
  obtain ⟨value,word⟩ := src.word s (attemptState s i.bits)
  have machine := inv.endpoint.refined.machine
  have writable := (dst.writable machine.images machine.privateWrites active).memStore src.address value
  exact dst.gate_of_writable (i := i) upc next (by rwa [ext,word])

theorem MainStorePair.quiet (pair : MainStorePair) {h s w}
    (inv : Invariant installed h s w) (active : gateUser s) (pc : s.RIP = pair.source.pc)
    (i : StepInputs) (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    Quiet h s w (.run i) := by
  have hist : h ≠ [] := by
    intro empty
    cases inv.reached with
    | snoc => simp at empty
    | boot _ loaded =>
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      rw [entry] at pc
      cases pair <;> contradiction
  apply pair.source.chain pair.destination inv hist active pc i
  · cases pair <;> decide
  · cases pair <;> decide
  · intro u user ip
    simp only [enterSite,user.1,user.2,ip]
    cases pair <;> rfl
  · exact beforePause

end ProvableZdr.Gate.Proof.GateCase
