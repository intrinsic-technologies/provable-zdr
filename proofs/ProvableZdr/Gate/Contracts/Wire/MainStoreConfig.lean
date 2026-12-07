import ProvableZdr.Gate.Contracts.Wire.MainStoreChain

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Loader X86 X86Proofs X86.UserProcess

/-- Both FAIL paths reload the same eight-byte session descriptor from CONFIG. -/
theorem config_readable {h s} (layout : Control.ImageLayout h s) (priv : Control.PrivateWrites s.external)
    (active : gateUser s) : Readable s.external 0x44e010 8 := by
  constructor
  · decide
  intro j hj
  let addr := BitVec.ofNat 64 (0x44e010 + j)
  have val : addr.toNat = 0x44e010 + j := Nat.mod_eq_of_lt (by omega)
  have byte := Cleanup.writable_gate_bss layout priv active (a := addr)
    (by rw [val]; omega) (by rw [val]; omega)
  obtain ⟨m,mapped,write⟩ := byte.2.1 0 (by decide)
  refine ⟨m,by simpa [val] using mapped,?_⟩
  change m.pagePermissions.write = true at write
  change m.pagePermissions.allows .read = true
  simp [AddressSpace.Permissions.allows,write]

def failConfigPC (second : Bool) : BitVec 64 := if second then 0x401157 else 0x401068

noncomputable def failConfigLocation : Bool → Control.Location
  | false => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,128,379,Img.Fn.f_400980.b128 Img.place_f_400980⟩
  | true => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,139,436,Img.Fn.f_400980.b139 Img.place_f_400980⟩

theorem failConfig_guard (second : Bool) {t : KernelState} (rip : t.RIP = failConfigPC second)
    (read : Readable t.external 0x44e010 8) : Control.guards (failConfigPC second) t (failConfigLocation second).body := by
  cases second with
  | false =>
    change t.RIP = 0x401068 at rip
    have p377 : Img.place_f_400980.pc Img.Fn.f_400980.code 377 = 0x40105c := rfl
    have p378 : Img.place_f_400980.pc Img.Fn.f_400980.code 378 = 0x401061 := rfl
    have p379 : Img.place_f_400980.pc Img.Fn.f_400980.code 379 = 0x401068 := rfl
    have p380 : Img.place_f_400980.pc Img.Fn.f_400980.code 380 = 0x40106f := rfl
    have p381 : Img.place_f_400980.pc Img.Fn.f_400980.code 381 = 0x401074 := rfl
    have p382 : Img.place_f_400980.pc Img.Fn.f_400980.code 382 = 0x40107b := rfl
    simp [failConfigPC,failConfigLocation,Img.Fn.f_400980.b128,Control.guards,Lift.Guard,p377,p378,p379,p380,p381,p382]
    constructor
    · exact (forAllInputs_dataLoadPre (addr := fun _ => (0x44e010 : BitVec 64)) rip).2 read
    · apply Lift.WriteGuard.writesOk_of_noMem
      intro c mem addr
      change c ∈ [Component.reg 7,Component.rip] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> exact fun h => h
  | true =>
    change t.RIP = 0x401157 at rip
    have p434 : Img.place_f_400980.pc Img.Fn.f_400980.code 434 = 0x40114b := rfl
    have p435 : Img.place_f_400980.pc Img.Fn.f_400980.code 435 = 0x401150 := rfl
    have p436 : Img.place_f_400980.pc Img.Fn.f_400980.code 436 = 0x401157 := rfl
    have p437 : Img.place_f_400980.pc Img.Fn.f_400980.code 437 = 0x40115e := rfl
    have p438 : Img.place_f_400980.pc Img.Fn.f_400980.code 438 = 0x401163 := rfl
    have p439 : Img.place_f_400980.pc Img.Fn.f_400980.code 439 = 0x40116a := rfl
    simp [failConfigPC,failConfigLocation,Img.Fn.f_400980.b139,Control.guards,Lift.Guard,p434,p435,p436,p437,p438,p439]
    constructor
    · exact (forAllInputs_dataLoadPre (addr := fun _ => (0x44e010 : BitVec 64)) rip).2 read
    · apply Lift.WriteGuard.writesOk_of_noMem
      intro c mem addr
      change c ∈ [Component.reg 7,Component.rip] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> exact fun h => h

theorem failConfig_gate (second : Bool) {u : KernelState} {i : StepInputs}
    (pc : u.RIP = failConfigPC second) (read : Readable u.external 0x44e010 8) (next : ReadyToStepAt i.tsc i.pageFaultPresent u) : Control.GateInstruction u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := next.midRep
  refine ⟨⟨failConfigLocation second,pc ▸ (by cases second <;> kernel_rfl),?_⟩,fun _ => mid.of_inputs,?_⟩
  · intro v view j
    have vp : v.RIP = failConfigPC second := view.rip.trans pc
    rw [vp]
    exact failConfig_guard second (t := attemptState v j.bits) vp ((view.readable _ _).mpr read)
  · intro repeatFlag
    rw [next.ready.repeatClear] at repeatFlag
    contradiction

def failConfigSource (second : Bool) : MainRipStore := if second then .at401150 else .at401061

theorem failConfig_quiet (second : Bool) {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = (failConfigSource second).pc) (i : StepInputs)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    Quiet h s w (.run i) := by
  have hist : h ≠ [] := by
    intro empty
    cases inv.reached with
    | snoc => simp at empty
    | boot _ loaded =>
      rw [(boot_machine (img := Img.image) rfl loaded).entry] at pc
      cases second <;> contradiction
  apply (failConfigSource second).at_destination (dst := failConfigPC second) inv hist active pc i
  · cases second <;> decide
  · cases second <;> decide
  · intro u atPC next frame
    obtain ⟨value,word⟩ := (failConfigSource second).word s (attemptState s i.bits)
    have machine := inv.endpoint.refined.machine
    apply failConfig_gate second (i := i) atPC _ next
    rw [frame,word]
    exact (config_readable machine.images machine.privateWrites active).memStore _ value
  · cases second <;> decide
  · intro u user ip
    simp only [enterSite,user.1,user.2,ip]
    cases second <;> rfl
  · exact beforePause

end ProvableZdr.Gate.Proof.GateCase
