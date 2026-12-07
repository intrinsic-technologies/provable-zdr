import ProvableZdr.Gate.Proof.Pid1Prov.EncoderBuffer
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderHeadInputs
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderStoreInputs
import ProvableZdr.Gate.Proof.Pid1Prov.TransferEdges

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax Census Census.Prov Sub.Kept

private theorem headerInputs : HeaderArm.Inputs := by
  intro h s w inv src on pc
  obtain ⟨p, _, ptr, _, cursor, di, _, _⟩ := encoderHeadInputs_of_source inv src on pc
  exact ⟨BitVec.ofNat 64 p.cursor, by cases p <;> decide, ptr, cursor, di⟩

private theorem cursorAtBase (arm : HeaderArm) (inputs : HeaderArm.Inputs) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = arm.baseLoad) : (s.regValue arm.indexReg).toNat ≤ 0x80 := by
  have cover : HeaderArm.CoversPC arm.cursorRow arm.baseLoad := by cases arm <;> decide
  exact arm.cursorAt inputs inv src on (pc ▸ cover)

/-- The qword payload uses the cursor incremented by the LEA at 0x4064e5. -/
private theorem qwordPayloadIndex (inputs : HeaderArm.Inputs) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = HeaderArm.qword.baseLoad) : (s.regValue .rax).toNat ≤ 0x81 := by
  have cover : HeaderArm.CoversPC HeaderArm.advanced HeaderArm.qword.baseLoad := by decide
  obtain ⟨_, e, _, _, old, sf, sel, ip, run, regs⟩ :=
    HeaderArm.fromAnchor HeaderArm.advancedClosed (pc := 0x4064e5) rfl rfl rfl rfl rfl
      inv src on (pc ▸ cover)
  have cursorCover : HeaderArm.CoversPC HeaderArm.qword.cursorRow 0x4064e5 := by decide
  have bound : (e.before.regValue .rcx).toNat ≤ 0x80 :=
    HeaderArm.qword.cursorAt inputs old sf sel (ip ▸ cursorCover)
  have advance : e.after.regValue .rax = e.before.regValue .rcx + 1 :=
    (F406410.row4064e5.step old.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.writes
  rw [regs .rax (List.mem_singleton_self _), advance, BitVec.toNat_add]
  change ((e.before.regValue .rcx).toNat + 1) % 2^64 ≤ 0x81
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem payloadAtBase (arm : HeaderArm) (inputs : HeaderArm.Inputs) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = arm.baseLoad) : (s.regValue arm.afterReg).toNat ≤ 0x81 := by
  have bound := cursorAtBase arm inputs inv src on pc
  cases arm <;> first
    | exact Nat.le_trans bound (by decide)
    | exact qwordPayloadIndex inputs inv src on pc

/-- The base load supplies the buffer and preserves the cursor for the first store. -/
private theorem firstStoreStep (arm : HeaderArm) (inputs : HeaderArm.Inputs) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true)
    (pc : s.RIP.toNat = arm.baseLoad) (next : u.RIP.toNat = arm.firstStore) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have check : encoderIndexPointer arm.firstStore arm.baseReg arm.indexReg = true := by
    cases arm <;> decide +kernel
  have kept : regsOK arm.cursorRow arm.baseLoad = true := by cases arm <;> decide +kernel
  apply encoderBufferLanding (next ▸ check) reached (arm.baseStep inputs inv src on pc step)
  rw [own_regs kept inv on pc step _ (List.mem_singleton_self _)]
  exact Nat.le_trans (cursorAtBase arm inputs inv src on pc) (by decide)

/-- Recover both registers at the base load and carry them to the second store. -/
private theorem secondStoreStep (arm : HeaderArm) (inputs : HeaderArm.Inputs) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true)
    (pc : s.RIP.toNat = arm.nextSource) (check : encoderIndexPointer u.RIP.toNat arm.baseReg arm.afterReg = true) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have cover : HeaderArm.CoversPC arm.payloadRow arm.nextSource := by cases arm <;> decide
  obtain ⟨_, _, _, _, old, sf, sel, ip, run, regs⟩ :=
    HeaderArm.fromAnchor (HeaderArm.closed arm).2 rfl rfl rfl rfl rfl inv src on (pc ▸ cover)
  have kept : regsOK arm.payloadRow arm.nextSource = true := by cases arm <;> decide +kernel
  have fromBase (r) (mem : r ∈ arm.payloadRow.regs) :=
    (own_regs kept inv on pc step r mem).trans (regs r mem)
  have preserve : regsOK {anchors := [], live := [], regs := [arm.afterReg]} arm.baseLoad = true := by
    cases arm <;> decide +kernel
  apply encoderBufferLanding check reached
  · rw [fromBase arm.baseReg (List.mem_cons_self ..)]
    exact arm.baseStep inputs old sf sel ip run
  · rw [fromBase arm.afterReg (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
      own_regs preserve old sel ip run _ (List.mem_singleton_self _)]
    exact payloadAtBase arm inputs old sf sel ip

/-- All nine incoming edges to indexed stores in Encoder::head. -/
theorem encoderIndexStoreStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : (s.RIP.toNat, u.RIP.toNat) ∈ encoderIndexPairs) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  simp only [encoderIndexPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with p | p | p | p | p | p | p | p | p
  · exact firstStoreStep .small headerInputs inv src on step reached p.1 p.2
  · exact firstStoreStep .byte headerInputs inv src on step reached p.1 p.2
  · exact firstStoreStep .word headerInputs inv src on step reached p.1 p.2
  · exact firstStoreStep .dword headerInputs inv src on step reached p.1 p.2
  · exact firstStoreStep .qword headerInputs inv src on step reached p.1 p.2
  · exact secondStoreStep .byte headerInputs inv src on step reached p.1 (by rw [p.2]; decide +kernel)
  · exact secondStoreStep .word headerInputs inv src on step reached p.1 (by rw [p.2]; decide +kernel)
  · exact secondStoreStep .dword headerInputs inv src on step reached p.1 (by rw [p.2]; decide +kernel)
  · exact secondStoreStep .qword headerInputs inv src on step reached p.1 (by rw [p.2]; decide +kernel)

end ProvableZdr.Gate.Proof.Pid1Prov
