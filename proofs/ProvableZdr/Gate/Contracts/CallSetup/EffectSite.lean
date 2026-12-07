import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The located release instruction, its x86 model, and agreement with the
ordered write evaluator used by the call-stack and cleanup consumers. -/
structure GateEffectSite where
  pc : BitVec 64
  bytes : List UInt8
  effect : KernelState → X86Proofs.Effect
  pre : KernelState → Prop
  loc : Control.Location
  placed : Control.locate pc = some loc
  text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code
  short : bytes.length < 2^32
  free : refusalFree bytes = true
  range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString
  guard : ∀ s, Control.guards pc s loc.body → pre s
  emits : ∀ s, writesAt pc s loc.body = (effect s).writes
  model : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange pc bytes) effect
  exactModel : ∀ tsc pf, StepExactAt tsc pf pre (codeRange pc bytes) effect

/-- For any accepted instruction decision at this site, all CPU components
satisfy the decoded effect and RAM is precisely the ordered list of stores.
This also covers memory operands that are evaluated through registers. -/
theorem GateEffectSite.step {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := by
  obtain ⟨ref,existsRef,_⟩ := m.user active
  have region := row.range
  rw [←atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have guards := gate.pre (atPC.symm ▸ row.placed) i
  rw [atPC] at guards
  have text := m.fetch active row.text
  have ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨v,one,_,holds,mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef (gate.ready region.2.2 i)
    (row.model _ _) (row.exactModel _ _) text (row.guard _ guards) (refusal_of_codeAt s row.bytes row.free encoded low)
  cases (Step.Result.next.inj (one.symm.trans run)).1
  refine ⟨holds,?_⟩
  rw [mem,applyWrites_byteStores]
  unfold pid1Stores
  rw [atPC,row.placed]
  simp only [row.emits]

end ProvableZdr.Gate.Proof.CallSetup
