import ProvableZdr.Gate.CryptoBridge.AesGcm.OperandAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program Proof Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- At a matched operation of the watched wrapper trace, its valid entry and
the pre-CALL deployment supply the guard, operand reads and destination bounds.
The full RAM may contain additional cells such as its private page tables. -/
theorem cursor_access [Bindings] (w : Wrapper) {edge : Edge} {initial : RamState}
    (v : Crypto.EntryView edge.after initial) (fp : Crypto.Footprint v .aesGcm)
    (x : (Crypto.operation w).1) (image : (Crypto.operation w).2.image = .aesGcm)
    {ret} (call : CryptoCall .aesGcm edge ret) (entry : edge.after.RIP.toNat = (Crypto.operation w).2.entry)
    (observed : (Crypto.operation w).2.observed edge.after x) (valid : (Crypto.operation w).2.valid initial x)
    {s : lifted.State} (path : (program.sem (dialect Extracted.programImage)).Reaches
      ⟨lifted.locationOf (entryLabel w) (watchedRAM initial v.watch), []⟩ s)
    {pc ib pre eff reads flags cs} (spec : InstrSpec pc ib pre eff reads flags cs)
    {ρ : RegMap} {n : Nat} {ix : Vector (Fin n) (Reg.operands reads flags).length}
    (operands : operandsOk ρ (Reg.operands reads flags) ix = true) {vs : Values Value n} {partialState : RamState}
    (rip : partialState.RIP = pc) (regs : At ρ vs partialState)
    (atOp : AtOperation Extracted.programImage (.exec pc pre eff (Reg.operands reads flags))
      (vs.select ix) partialState.external (program.blocks s.location.label) s.location.arguments s.location.store)
    {full : RamState} {k : KernelState} (cpu : Ascon.AtCPU v.watch full k)
    (ipEq : partialState.RIP = full.RIP) (regEq : partialState.GPR = full.GPR)
    (ext : ExtendsStore partialState.external full.external)
    (resident : ResidentFootprint (LinuxUserProofs.Memory.space k.external)
      (w.writeFootprint (CryptoImage.aesGcm.output edge.after) (reg edge.after .rsp) (reg edge.after .rsp))) :
    pre partialState ∧ OperandAccess partialState k (eff partialState) ∧
      ∀ wr ∈ (eff partialState).writes, ∀ a, wr.component.Covers a →
        w.writeFootprint (CryptoImage.aesGcm.output edge.after) (reg edge.after .rsp) (reg edge.after .rsp) a.toNat := by
  have restricted := watched_valid w v fp x image entry observed valid
  obtain ⟨guard, bounded⟩ := entry_instruction w x image restricted path spec operands rip regs atOp
    (fun _ hit => restricted_writes w v fp x image call entry observed valid path hit)
  have start : WatchedStore v.watch (watchedRAM initial v.watch).external := fun _ cell => watchedRAM_present cell
  have support := (WatchedStore.reaches
    (s := ⟨lifted.locationOf (entryLabel w) (watchedRAM initial v.watch), []⟩) start path).atOperation atOp
  exact ⟨guard, .of_watched (ipEq.trans cpu.rip) (regEq.trans cpu.regs) support ext cpu.bytes resident bounded, bounded⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
