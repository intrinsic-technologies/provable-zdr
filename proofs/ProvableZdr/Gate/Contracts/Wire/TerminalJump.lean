import ProvableZdr.Gate.Contracts.Wire.CheckedWrite
import ProvableZdr.Gate.Contracts.Wire.Ordinary
import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserPrelude X86 X86.UserProcess X86Proofs

local instance terminalJumpBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

private noncomputable abbrev epilogueLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,4,14,Img.Fn.f_400980.b4 Img.place_f_400980⟩

private theorem epilogue_located : Control.locate 0x4009a6 = some epilogueLocation := by kernel_rfl

theorem epilogue_guard {s : KernelState} (pc : s.RIP = 0x4009a6) (i : StepInputs) :
    Control.guards s.RIP (attemptState s i.bits) epilogueLocation.body := by
  have p14 : Img.place_f_400980.pc Img.Fn.f_400980.code 14 = 0x4009a6 := rfl
  have p15 : Img.place_f_400980.pc Img.Fn.f_400980.code 15 = 0x4009aa := rfl
  have p16 : Img.place_f_400980.pc Img.Fn.f_400980.code 16 = 0x4009ab := rfl
  have p17 : Img.place_f_400980.pc Img.Fn.f_400980.code 17 = 0x4009ad := rfl
  have p18 : Img.place_f_400980.pc Img.Fn.f_400980.code 18 = 0x4009af := rfl
  have p19 : Img.place_f_400980.pc Img.Fn.f_400980.code 19 = 0x4009b1 := rfl
  have p20 : Img.place_f_400980.pc Img.Fn.f_400980.code 20 = 0x4009b3 := rfl
  have p21 : Img.place_f_400980.pc Img.Fn.f_400980.code 21 = 0x4009b4 := rfl
  simp [Img.Fn.f_400980.b4, Control.guards, X86Proofs.Lift.Guard,
    p14,p15,p16,p17,p18,p19,p20,p21,pc]
  apply X86Proofs.Lift.WriteGuard.writesOk_of_noMem
  intro c member addr
  change c ∈ [Component.reg 4, Component.flags, Component.rip] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact fun h => h

private theorem epilogue_enter {u : KernelState} (user : gateUser u) (pc : u.RIP = 0x4009a6) :
    enterSite u = none := by
  simp only [enterSite,user.1,user.2,pc]
  rfl

/-- A short DOC or READY write jumps to the epilogue. The terminal FAIL
continuation has the same target. This discharges the whole accepted Edge,
from the measured jump to the next lifted guard. -/
theorem cleanup_jump_effect {h s w} (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (active : gateUser s) (k : Fin 3) (pc : s.RIP = cleanupJump k) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4009a6 ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨u,step,ext,ip,ready,fixed⟩ := cleanup_jump_state inv active k pc i
  have selected : gateUser u := by simpa only [gateUser,ext] using active
  have gate : Control.GateInstruction u := by
    letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
    letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
    letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel i.tsc i.pageFaultPresent
    have mid : ReadyMidRepAt i.tsc i.pageFaultPresent u := ready.midRep
    refine ⟨⟨epilogueLocation,ip ▸ epilogue_located,?_⟩,fun _ => mid.of_inputs,?_⟩
    · intro t view
      exact epilogue_guard (view.rip.trans ip)
    intro flag
    rw [ready.ready.repeatClear] at flag
    contradiction
  let eff := jmpEffect (cleanupJump k) 5 ((wireDisp32 (cleanupJump k) 1).signExtend 64)
  have noMem : ∀ x ∈ eff.writes,
      x.component.isMem = false := by intros; contradiction
  have ref := (Successor.ordinary_registers (i := i) inv nonempty active step
    (effect := fun _ => eff) ext noMem fixed gate
    (ip ▸ (by decide +kernel : Successor.MainInterior (0x4009a6 : BitVec 64).toNat))
    (epilogue_enter selected ip)).2
  exact ⟨u,step,ip,register_effect_away inv nonempty active ext (ip ▸ (by decide)) ref⟩

end ProvableZdr.Gate.Contracts.Wire
