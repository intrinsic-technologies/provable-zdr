import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchProcessor
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Contracts.Wire.WriteControl

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs

private theorem repeat_code (n : Nat) (listed : n ∈ ReleasePC.repeatString) :
    RepStringIn Img.code (BitVec.ofNat 64 n) := by
  let pc := BitVec.ofNat 64 n
  refine ⟨Contracts.Wire.instructionBytes pc 3, ?_, ?_, ?_⟩
  case' refine_3 =>
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (n - 0x400000) 3
  all_goals
    try dsimp only [pc]
    simp only [ReleasePC.repeatString, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The lifted operations at the restored instruction are enabled in a state
with the same user registers, address space, and readable bytes. -/
def SwitchInLocation (u : KernelState) : Prop :=
  ∀ loc, Control.locate u.RIP = some loc → ∀ t, Control.GuardFrame t u →
    ∀ i : StepInputs, Control.guards t.RIP (attemptState t i.bits) loc.body

/-- The measured gate image supplies the concrete opcode at every certified REP location. -/
theorem repeat_of_image {h s} (layout : Control.ImageLayout h s) (sel : Control.selected s)
    (listed : s.RIP.toNat ∈ ReleasePC.repeatString) : RepStringAt s.external s.RIP := by
  have text : RepStringIn Img.code s.RIP := by simpa using repeat_code s.RIP.toNat listed
  obtain ⟨task, found, _⟩ := (privconst% ProvableZdr.Gate.Proof.Successor
    ProvableZdr.Gate.Proof.Successor.selected_task) sel
  exact text.repStringAt (VM.codeIn_of_space sel.1 found (layout.taskSpace task found)
    (Cleanup.gate_code_in_image layout))

/-- The selected parent fetches each measured REP opcode from the executable image
after the scheduler restores its context. -/
theorem switchIn_repeat {h s w u es old} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.schedule pid1) = .next u es) (sel : Control.selected u)
    (saved : CapturedGateAt h s u old) (repeating : u.Repeat_String_Operation = true) :
    RepStringAt u.external u.RIP := by
  obtain ⟨_,_,_,_,_,gate,capture,_⟩ := saved
  have flag : u.Repeat_String_Operation = old.Repeat_String_Operation := congrArg Machine.ThreadContext.Repeat_String_Operation capture
  have pc : u.RIP = old.RIP := congrArg Machine.ThreadContext.RIP capture
  have listed : u.RIP.toNat ∈ ReleasePC.repeatString := pc ▸ (gate.repeated (flag ▸ repeating)).1
  have layout := (schedule_memory src.machine step).image (d := .schedule pid1) (es := es)
    inv.endpoint.refined.machine.images
  exact repeat_of_image layout sel listed

end ProvableZdr.Gate.Proof.QuietRest
