import ProvableZdr.Gate.Contracts.Wire.MainStoreRun
import X86Proofs.Lift.Generated.Footprints.MovLoad

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- At the first instruction after the successful write-length check, the
measured load reads the counter from the eight-byte SESSION slot. -/
theorem reply_counter_load {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400f8e) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400f95 ∧
      u.regValue .rax = memLoad s.external 0x5510d0 64 ∧ u.external = s.external := by
  let bytes : List UInt8 := [0x48,0x8b,0x05,0x3b,0x01,0x15,0x00]
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))
  have textIn : ∀ x ∈ codeRange 0x400f8e bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xf8e 7 <;> decide +kernel
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP bytes) s := pc ▸ fetch
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  obtain ⟨task,live,_⟩ := machine.user active
  have writable : Writable Img.code s.external 0x5510d0 8 :=
    MainRipStore.at400fa2.writable machine.images machine.privateWrites active
  have read : Readable s.external 0x5510d0 8 := by
    refine ⟨writable.1,?_⟩
    intro j hj
    obtain ⟨m,mapped,perm⟩ := writable.2.1 j hj
    refine ⟨m,mapped,?_⟩
    change m.pagePermissions.write = true at perm
    change m.pagePermissions.allows .read = true
    simp [AddressSpace.Permissions.allows,perm]
  have pre := (forAllInputs_dataLoadPre (s := attemptState s i.bits)
    (addr := fun _ => (0x5510d0 : BitVec 64)) (len := 8) pc).2 read
  obtain ⟨u,run,_,holds,ext⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (pc ▸ (by decide)) i)
    (StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x400f8e 0x48 (by decide) 0 (.rip 0x15013b) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x400f8e 0x48 (by decide) 0 (.rip 0x15013b) (by decide) (by decide) (by decide)) _ _)
    fetch pre (refusal_of_codeAt s bytes (by decide) encoded low)
  exact ⟨u,run,holds.rip,holds.writes,ext⟩

end ProvableZdr.Gate.Proof.GateCase
