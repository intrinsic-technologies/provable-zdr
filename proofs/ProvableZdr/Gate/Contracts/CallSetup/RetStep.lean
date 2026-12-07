import ProvableZdr.Gate.Contracts.CallSetup.OrdinaryEffect
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.VM

private noncomputable def retFetch (n : Nat) : Bool :=
  let sec := Img.textSection
  let off := n - 0x400000
  decide (chunkedRead sec.bytes off 1 = [0xc3] ∧ off + 1 ≤ sec.bytes.size ∧
    sec.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧ n ∉ ReleasePC.repeatString ∧ gatePopsFrame n = true)

private theorem fetched : (retGuardRows.map (fun r => r.pc.toNat)).all retFetch = true := by decide +kernel

/-- An accepted run at any reached gate RET leaves the entire backing and
all task tables intact. RET loads RIP from the word at the old RSP and
adds eight to that RSP. -/
theorem gate_ret_execution {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat-0x400000)) = 0xc3)
    (run : Engine.step P s (.run i) = .next u es) :
    Ordinary pid1 s i u ∧ stackChange ⟨s,.run i,u,es⟩ = .pop ∧ u.RIP = stackTop s ∧ stackPtr u = stackPtr s + 8 ∧ u.external = s.external := by
  have gate := m.gateAt active lo hi
  obtain ⟨loc,located,_⟩ := gate.location
  have measured : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate,ok,guard,bind,Option.bind,failure] at located
  have site := measured_ret_in_table lo hi measured opcode
  obtain ⟨r,mem,atPC⟩ := List.mem_map.mp site
  have checked := List.all_eq_true.mp fetched _ (List.mem_map.mpr ⟨r,mem,congrArg BitVec.toNat atPC⟩)
  simp only [retFetch,BitVec.ofNat_toNat,decide_eq_true_eq] at checked
  obtain ⟨bytes,bounds,place,single,pops⟩ := checked
  have pre := r.pre gate atPC.symm i
  obtain ⟨task,live,_⟩ := m.user active
  have fetch := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have model := StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) i.tsc i.pageFaultPresent
  have good := refusal_of_codeAt s [0xc3] (by decide) code low
  have ordinary := ordinary_of_accepted_effect task live (gate.ready single i) model fetch pre good run
  have empty := (Step.Result.next.inj (run.symm.trans ordinary.step)).2
  have pop := stackChange_of_retPC active ordinary pops
  obtain ⟨v,step,_,holds,back⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    model
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    good
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact ⟨ordinary,empty ▸ pop,holds.rip,holds.writes,back⟩

theorem gate_ret_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat-0x400000)) = 0xc3)
    (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = stackTop s ∧ stackPtr u = stackPtr s + 8 ∧ u.external = s.external :=
  (gate_ret_execution m active lo hi opcode run).2.2

end ProvableZdr.Gate.Proof.CallSetup
