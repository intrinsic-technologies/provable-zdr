import ProvableZdr.Gate.Contracts.Wire.MainStoreChain

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

inductive StoreContinuation where | documentLength | documentSize | committed | weights

def StoreContinuation.pc : StoreContinuation → BitVec 64
  | .documentLength => 0x400d60
  | .documentSize => 0x400d6a
  | .committed => 0x400fa9
  | .weights => 0x401000

noncomputable def StoreContinuation.location : StoreContinuation → Control.Location
  | .documentLength => ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 76, 205, Img.Fn.f_400980.b76 Img.place_f_400980⟩
  | .documentSize => ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 76, 208, Img.Fn.f_400980.b76 Img.place_f_400980⟩
  | .committed => ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 114, 335, Img.Fn.f_400980.b114 Img.place_f_400980⟩
  | .weights => ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 121, 352, Img.Fn.f_400980.b121 Img.place_f_400980⟩

theorem StoreContinuation.located (c : StoreContinuation) : Control.locate c.pc = some c.location := by
  cases c <;> kernel_rfl

theorem StoreContinuation.guard_at (c : StoreContinuation) {s : KernelState} (pc : s.RIP = c.pc) :
    Control.guards c.pc s c.location.body := by
  cases c with
  | documentLength =>
    have p204 : Img.place_f_400980.pc Img.Fn.f_400980.code 204 = 0x400d56 := rfl
    have p205 : Img.place_f_400980.pc Img.Fn.f_400980.code 205 = 0x400d60 := rfl
    have p206 : Img.place_f_400980.pc Img.Fn.f_400980.code 206 = 0x400d62 := rfl
    have p207 : Img.place_f_400980.pc Img.Fn.f_400980.code 207 = 0x400d64 := rfl
    have p208 : Img.place_f_400980.pc Img.Fn.f_400980.code 208 = 0x400d6a := rfl
    have p209 : Img.place_f_400980.pc Img.Fn.f_400980.code 209 = 0x400d6e := rfl
    change s.RIP = 0x400d60 at pc
    simp [StoreContinuation.pc, StoreContinuation.location, Img.Fn.f_400980.b76, Control.guards, Lift.Guard, p204, p205, p206, p207, p208, p209, pc]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c mem addr
    change c ∈ [Component.reg 1, Component.rip] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact fun h => h
  | documentSize =>
    have p204 : Img.place_f_400980.pc Img.Fn.f_400980.code 204 = 0x400d56 := rfl
    have p205 : Img.place_f_400980.pc Img.Fn.f_400980.code 205 = 0x400d60 := rfl
    have p206 : Img.place_f_400980.pc Img.Fn.f_400980.code 206 = 0x400d62 := rfl
    have p207 : Img.place_f_400980.pc Img.Fn.f_400980.code 207 = 0x400d64 := rfl
    have p208 : Img.place_f_400980.pc Img.Fn.f_400980.code 208 = 0x400d6a := rfl
    have p209 : Img.place_f_400980.pc Img.Fn.f_400980.code 209 = 0x400d6e := rfl
    change s.RIP = 0x400d6a at pc
    simp [StoreContinuation.pc, StoreContinuation.location, Img.Fn.f_400980.b76, Control.guards, Lift.Guard, p204, p205, p206, p207, p208, p209, pc]
    apply Lift.WriteGuard.writesOk_of_noMem
    intro c mem addr
    change c ∈ [Component.reg 15, Component.rip] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact fun h => h
  | committed =>
    have p333 : Img.place_f_400980.pc Img.Fn.f_400980.code 333 = 0x400f9f := rfl
    have p334 : Img.place_f_400980.pc Img.Fn.f_400980.code 334 = 0x400fa2 := rfl
    change s.RIP = 0x400fa9 at pc
    simp [StoreContinuation.pc, StoreContinuation.location, Img.Fn.f_400980.b114, Control.guards, Lift.Guard, p333, p334]
  | weights =>
    have p350 : Img.place_f_400980.pc Img.Fn.f_400980.code 350 = 0x400ff3 := rfl
    have p351 : Img.place_f_400980.pc Img.Fn.f_400980.code 351 = 0x400ff9 := rfl
    change s.RIP = 0x401000 at pc
    simp [StoreContinuation.pc, StoreContinuation.location, Img.Fn.f_400980.b121, Control.guards, Lift.Guard, p350, p351]

theorem StoreContinuation.gate (c : StoreContinuation) {u : KernelState} {i : StepInputs}
    (pc : u.RIP = c.pc) (next : ReadyToStepAt i.tsc i.pageFaultPresent u) : Control.GateInstruction u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := next.midRep
  refine ⟨⟨c.location,pc ▸ c.located,?_⟩,fun _ => mid.of_inputs,?_⟩
  · intro v view j
    have vp : v.RIP = c.pc := view.rip.trans pc
    rw [vp]
    exact c.guard_at (s := attemptState v j.bits) vp
  · intro repeatFlag
    rw [next.ready.repeatClear] at repeatFlag
    contradiction

def StoreContinuation.source : StoreContinuation → MainRipStore
  | .documentLength => .at400d56
  | .documentSize => .at400d64
  | .committed => .at400fa2
  | .weights => .at400ff9

theorem StoreContinuation.quiet (c : StoreContinuation) (interior : c ≠ .committed)
    {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (pc : s.RIP = c.source.pc) (i : StepInputs)
    (beforePause : ¬(Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before)) :
    Quiet h s w (.run i) := by
  have history : h ≠ [] := by
    intro empty
    cases inv.reached with
    | snoc => simp at empty
    | boot _ loaded =>
      rw [(boot_machine (img := Img.image) rfl loaded).entry] at pc
      cases c <;> contradiction
  apply c.source.at_destination (dst := c.pc) inv history active pc i
  · cases c <;> decide
  · cases c <;> decide
  · intro u atPC ready _
    exact c.gate (i := i) atPC ready
  · cases c <;> first | contradiction | decide
  · intro u user atPC
    simp only [enterSite,user.1,user.2,atPC]
    cases c <;> rfl
  · exact beforePause

end ProvableZdr.Gate.Proof.GateCase
