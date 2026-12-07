import ProvableZdr.Gate.Contracts.CallSetup.Site

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.VM

/-- Project the guard on the indicated IR operation, keeping the instruction's own PC. -/
private def atNode (pc : BitVec 64) (s : KernelState) {n : Nat} :
    (b : Body KernelData n) → Nat → Prop
  | .terminate _, _ => True
  | .letOp op _ _, 0 => match op with
    | .exec addr pre eff _ => pc = addr → Lift.Guard Img.code pre eff s s.external
    | _ => True
  | .letOp _ _ tail, i+1 => atNode pc s tail i

private theorem guardNode {pc s n} (b : Body KernelData n) (i : Nat) :
    Control.guards pc s b → atNode pc s b i := by
  induction i generalizing n with
  | zero => cases b with
    | terminate => exact fun _ => trivial
    | letOp op args tail => exact fun h => h.1
  | succ i ih => cases b with
    | terminate => exact fun _ => trivial
    | letOp op args tail => exact fun h => ih tail h.2

private structure Measured (pc : BitVec 64) (disp : BitVec 32) : Prop where
  code : ∀ x ∈ codeRange pc (encodeCallRel32 disp), x ∈ Img.code
  target : (branchTarget pc 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit
  pre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc →
    ∀ i : StepInputs, ForAllInputs (DataPushPre s.RIP) (attemptState s i.bits)

private theorem fromNode {pc disp} (l : Control.Location) (index : Nat)
    (located : Control.locate pc = some l)
    (code : ∀ x ∈ codeRange pc (encodeCallRel32 disp), x ∈ Img.code)
    (dest : (branchTarget pc 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit)
    (node : ∀ (s : KernelState), atNode pc s l.body index →
      ForAllInputs (DataPushPre pc) s) : Measured pc disp := by
  refine ⟨code, dest, ?_⟩
  intro s gate ip inputs
  have loc : Control.locate s.RIP = some l := ip.symm ▸ located
  have row := guardNode _ index (gate.pre loc inputs)
  rw [ip] at row ⊢
  exact node _ row

/-- Each row uses the function, basic block, instruction and IR operation from
the measured lift. Lean checks the lookup, the five ELF bytes and the CALL guard. -/
local syntax "measured_call" term "," term "," term "," num "," num "," num "," num : tactic
macro_rules
  | `(tactic| measured_call $fn, $place, $body, $block, $instruction, $node, $offset) =>
    `(tactic|
      (let loc : Control.Location := ⟨⟨$fn, $place⟩, $block, $instruction,
          ($body $place)⟩
       apply fromNode loc $node (by kernel_rfl)
       · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
           (by simp [Img.sections]) $offset 5
         all_goals decide +kernel
       · decide +kernel
       · intro s guarded
         exact (guarded rfl).1))

private theorem site_401256 : Measured 0x401256 0x2fbfffe5 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b5, 5, 41, 21, 0x1256

private theorem site_401319 : Measured 0x401319 0x2fc00062 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b15, 15, 83, 21, 0x1319

private theorem site_401398 : Measured 0x401398 0x2fbffea3 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b20, 20, 105, 17, 0x1398

private theorem site_401547 : Measured 0x401547 0xffd004a4 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b31, 31, 171, 30, 0x1547

private theorem site_40191a : Measured 0x40191a 0xffd003f1 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b36, 36, 292, 37, 0x191a

private theorem site_401efb : Measured 0x401efb 0xffcff8d0 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b46, 46, 495, 37, 0x1efb

private theorem site_402288 : Measured 0x402288 0xffd04533 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b50, 50, 609, 36, 0x2288

private theorem site_402647 : Measured 0x402647 0xffcff6c4 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b54, 54, 729, 37, 0x2647

private theorem site_4034ee : Measured 0x4034ee 0x1fbfdf2d := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b157, 157, 1350, 29, 0x34ee

private theorem site_4035f6 : Measured 0x4035f6 0x1fbfdc25 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b158, 158, 1380, 40, 0x35f6

private theorem site_403fac : Measured 0x403fac 0x1fbfd46f := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b228, 228, 1824, 104, 0x3fac

private theorem site_40413d : Measured 0x40413d 0x1fbfd2de := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b229, 229, 1883, 69, 0x413d

private theorem site_4042d7 : Measured 0x4042d7 0x1fbfd144 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b230, 230, 1943, 71, 0x42d7

private theorem site_4043d8 : Measured 0x4043d8 0x1fbfce43 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b231, 231, 1973, 42, 0x43d8

private theorem site_40484b : Measured 0x40484b 0x1fbfc9d0 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b259, 259, 2150, 87, 0x484b

private theorem site_404a15 : Measured 0x404a15 0x1fbfc806 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b262, 262, 2221, 74, 0x4a15

private theorem site_404d4c : Measured 0x404d4c 0x2fbfc4ef := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b270, 270, 2355, 51, 0x4d4c

private theorem site_404f19 : Measured 0x404f19 0x1fbfc302 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b273, 273, 2410, 26, 0x4f19

private theorem site_4051b9 : Measured 0x4051b9 0x1fbfc062 := by
  measured_call Img.Fn.f_4011a0.fn, Img.place_f_4011a0, Img.Fn.f_4011a0.b276, 276, 2501, 100, 0x51b9

private theorem site_40659f : Measured 0x40659f 0x2fbfaddc := by
  measured_call Img.Fn.f_406580.fn, Img.place_f_406580, Img.Fn.f_406580.b1, 1, 9, 6, 0x659f

/-- The dispatcher supplies the data-model push precondition at every measured
crypto call; instruction fetch and the displacement use the same row. -/
theorem measured_call_pre {im e ret h} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret) :
    ∃ disp : BitVec 32, (branchTarget e.before.RIP 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit ∧
      CodeIn (codeRange e.before.RIP (encodeCallRel32 disp)) e.before ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent e.before) ∧
      (∀ i : StepInputs, ForAllInputs (DataPushPre e.before.RIP) (attemptState e.before i.bits)) := by
  have table : ∀ row ∈ ReleasePC.cryptoCalls, 0x400000 ≤ row.1 ∧ row.1 < 0x407000 ∧
      row.1 ∉ ReleasePC.repeatString := by decide +kernel
  obtain ⟨lo, hi, single⟩ := table _ call.call
  have selected := active call
  have gate := m.gateAt selected lo hi
  have existsRow : ∃ disp, Measured e.before.RIP disp := by
    have cases : ∀ row ∈ ReleasePC.cryptoCalls, row.1 ∈ [0x401256, 0x401319, 0x401398, 0x401547, 0x40191a, 0x401efb, 0x402288, 0x402647, 0x4034ee, 0x4035f6, 0x403fac, 0x40413d, 0x4042d7, 0x4043d8, 0x40484b, 0x404a15, 0x404d4c, 0x404f19, 0x4051b9, 0x40659f] := by decide +kernel
    have member := cases _ call.call
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    · rw [show e.before.RIP = 0x401256 from BitVec.toNat_inj.mp p]; exact ⟨_, site_401256⟩
    · rw [show e.before.RIP = 0x401319 from BitVec.toNat_inj.mp p]; exact ⟨_, site_401319⟩
    · rw [show e.before.RIP = 0x401398 from BitVec.toNat_inj.mp p]; exact ⟨_, site_401398⟩
    · rw [show e.before.RIP = 0x401547 from BitVec.toNat_inj.mp p]; exact ⟨_, site_401547⟩
    · rw [show e.before.RIP = 0x40191a from BitVec.toNat_inj.mp p]; exact ⟨_, site_40191a⟩
    · rw [show e.before.RIP = 0x401efb from BitVec.toNat_inj.mp p]; exact ⟨_, site_401efb⟩
    · rw [show e.before.RIP = 0x402288 from BitVec.toNat_inj.mp p]; exact ⟨_, site_402288⟩
    · rw [show e.before.RIP = 0x402647 from BitVec.toNat_inj.mp p]; exact ⟨_, site_402647⟩
    · rw [show e.before.RIP = 0x4034ee from BitVec.toNat_inj.mp p]; exact ⟨_, site_4034ee⟩
    · rw [show e.before.RIP = 0x4035f6 from BitVec.toNat_inj.mp p]; exact ⟨_, site_4035f6⟩
    · rw [show e.before.RIP = 0x403fac from BitVec.toNat_inj.mp p]; exact ⟨_, site_403fac⟩
    · rw [show e.before.RIP = 0x40413d from BitVec.toNat_inj.mp p]; exact ⟨_, site_40413d⟩
    · rw [show e.before.RIP = 0x4042d7 from BitVec.toNat_inj.mp p]; exact ⟨_, site_4042d7⟩
    · rw [show e.before.RIP = 0x4043d8 from BitVec.toNat_inj.mp p]; exact ⟨_, site_4043d8⟩
    · rw [show e.before.RIP = 0x40484b from BitVec.toNat_inj.mp p]; exact ⟨_, site_40484b⟩
    · rw [show e.before.RIP = 0x404a15 from BitVec.toNat_inj.mp p]; exact ⟨_, site_404a15⟩
    · rw [show e.before.RIP = 0x404d4c from BitVec.toNat_inj.mp p]; exact ⟨_, site_404d4c⟩
    · rw [show e.before.RIP = 0x404f19 from BitVec.toNat_inj.mp p]; exact ⟨_, site_404f19⟩
    · rw [show e.before.RIP = 0x4051b9 from BitVec.toNat_inj.mp p]; exact ⟨_, site_4051b9⟩
    · rw [show e.before.RIP = 0x40659f from BitVec.toNat_inj.mp p]; exact ⟨_, site_40659f⟩
  obtain ⟨disp, row⟩ := existsRow
  exact ⟨disp, row.target, m.fetch selected row.code, gate.ready single, row.pre gate rfl⟩

theorem call_push {im e ret h} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret) : Push e := by
  obtain ⟨disp, dest, fetch, ready, guard⟩ := measured_call_pre m call
  obtain ⟨effect, external⟩ := call_effect (disp := disp) call dest ready fetch guard
  exact push_of_effect effect external

end ProvableZdr.Gate.Proof.CallSetup
