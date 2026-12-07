import ProvableZdr.Gate.Proof.AttemptDrain
import ProvableZdr.Gate.Proof.Control
import X86Proofs.Lift.Sections
import LinuxUserProofs.Process.InstructionFrame

namespace ProvableZdr.Gate.Contracts.Sink
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

abbrev MeasuredEncoding (pc : BitVec 64) (ib : List UInt8) : Prop :=
  let off := pc.toNat - 0x400000
  (0 < ib.length ∧ ib.length < 2^32 ∧ refusalFree ib = true) ∧
  chunkedRead Img.textSection.bytes off ib.length = ib ∧
  ib.length ≤ Img.textSection.bytes.chunkSize ∧ off + ib.length ≤ Img.textSection.bytes.size ∧
  Img.textSection.address + BitVec.ofNat 64 off = pc

/-- The measured bytes and the reached guard give a certificate indexed by
the instantiated instruction's exact write components. -/
theorem measured_parent_step {s : KernelState} {i : StepInputs} {pc : BitVec 64}
    {caller : KernelData.UserExecution s.external pid1} (selected : s.external.userExecution? pid1 = some caller)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (image : CodeIn Img.code s) (atPC : s.RIP = pc) (ib : List UInt8) (encoding : MeasuredEncoding pc ib)
    {pre : KernelState → Prop} {effect : KernelState → Effect}
    (cert : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc ib) effect)
    (guard : pre (attemptState s i.bits)) :
    TwoProcessFrame.CertifiedRun s pid1 i (effect (attemptState s i.bits)).components := by
  obtain ⟨form, bytes, chunk, last, start⟩ := encoding
  have sub : ∀ x ∈ codeRange pc ib, x ∈ Img.code :=
    codeRange_sub_section (s := Img.textSection) (.head _) _ _ bytes chunk last start
  have code := image.mono sub
  have fetched : CodeIn (codeRange s.RIP ib) s := atPC ▸ code
  obtain ⟨bytesAt, low⟩ := codeAt_of_codeIn fetched form.1 form.2.1
  exact .ofStepEffect selected ready cert code guard (refusal_of_codeAt s ib form.2.2 bytesAt low)

/-- Every virtual byte in this instruction's write footprint has a writable mapping. -/
def WritableComponents (k : KernelData) (parts : List Component) : Prop :=
  ∀ part ∈ parts, ∀ a, part.Covers a →
    ∃ m, (LinuxUserProofs.Memory.space k).mappingAt? a.toNat = some m ∧ m.permissions.write = true

theorem WritableComponents.noMemory {k parts} (none : parts.any Component.isMem = false) :
    WritableComponents k parts := by
  intro part member a covered
  have no := List.any_eq_false.mp none part member
  cases part <;> simp_all [Component.Covers, Component.isMem]

private theorem writable_byte {s : KernelState} {p addr len}
    (guard : ForAllInputs (DataStorePre p addr len) s) {a : BitVec 64}
    (covered : (Component.mem (addr s) len).Covers a) :
    ∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? a.toNat = some m ∧ m.permissions.write = true := by
  obtain ⟨offset,inside,rfl⟩ := covered
  obtain ⟨_, ⟨low, access, _⟩⟩ := guard 0 false
  change Accessible .Memory_Write s.external (addr s) len at access
  change (addr s).toNat + len ≤ 2^47 at low
  have index : (BitVec.ofNat 64 offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
  have address := BitVec.toNat_add_of_lt (x := addr s) (y := BitVec.ofNat 64 offset) (by rw [index]; omega)
  obtain ⟨m,mapped,permission⟩ := access offset inside
  refine ⟨m,by rwa [address,index],?_⟩
  change m.pagePermissions.write = true at permission
  unfold AddressSpace.Mapping.pagePermissions at permission
  split at permission <;> first | exact permission | contradiction

theorem WritableComponents.store {s : KernelState} {p addr len}
    (guard : ForAllInputs (DataStorePre p addr len) s) :
    WritableComponents s.external [.mem (addr s) len, .rip] := by
  intro part member a covered
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact writable_byte guard covered
  · contradiction

theorem WritableComponents.push {s : KernelState} {p} (guard : ForAllInputs (DataPushPre p) s) :
    WritableComponents s.external [.reg 4, .mem (pushAddr s) 8, .rip] := by
  intro part member a covered
  rcases List.mem_cons.mp member with rfl | tail
  · contradiction
  · exact WritableComponents.store guard part tail a covered

/-- Use the same reached guard for the measured step and its write permissions. -/
theorem parent_row {s : KernelState} {i : StepInputs} {parts : List Component} {condition : Prop}
    (cert : condition → TwoProcessFrame.CertifiedRun s pid1 i parts)
    (writes : condition → WritableComponents s.external parts) (guard : condition) :
    ∃ cs, TwoProcessFrame.CertifiedRun s pid1 i cs ∧ WritableComponents s.external cs :=
  ⟨parts, cert guard, writes guard⟩

/-- Each ordinary parent PC supplies an instruction certificate for every
admitted input. The witness is the measured instruction's component list. -/
def ParentCertificateAt (pc : BitVec 64) : Prop := ∀ {s : KernelState} (i : StepInputs)
    {caller : KernelData.UserExecution s.external pid1}, s.external.userExecution? pid1 = some caller →
    ReadyToStepAt i.tsc i.pageFaultPresent s → Control.GateInstruction s → CodeIn Img.code s →
    s.RIP = pc → ∃ parts, TwoProcessFrame.CertifiedRun s pid1 i parts ∧ WritableComponents s.external parts

end ProvableZdr.Gate.Contracts.Sink
