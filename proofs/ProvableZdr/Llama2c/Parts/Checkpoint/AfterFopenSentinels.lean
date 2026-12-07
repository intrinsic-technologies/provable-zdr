import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.Deep

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.Deep

/-- `fopen` returning a FILE keeps `ReaderSentinels`.

    The `fopen`/`__fdopen` stack stores stay above `sp0 - 400`, the actual FILE
    malloc's tight post (`p.heap`, depth 720) writes no stack byte below
    `sp0 - 912`, and its heap stores miss the launch stack, so the band
    `[sp0 - 1705, sp0 - 912)` holding both bytes is kept (`Deep.ofFopenOpened`). -/
theorem afterFopenSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenSentinelsType l := by
  intro ds0 H0 a v ds ds' x y t outer o _rs frame sentinels pre context regs _entry _post nonNull malloc
    _ret _ex _atY _outside store _physical _kernel
  obtain ⟨p, nom, _log, hpa, hopRes⟩ := malloc
  obtain ⟨_k0, _hexp0, haEq⟩ := context
  have hE : a.E = heapEnv l := by rw [haEq]; rfl
  have hH : a.H = H0 := by rw [haEq]; rfl
  have hTp : a.tp = 0x418078 := by rw [haEq]; rfl
  have hOld0 : a.old = 0 := by rw [haEq]; rfl
  have hPE : p.a.E = heapEnv l := hpa.symm ▸ hE
  have hPH : p.a.H = H0 := hpa.symm ▸ hH
  have hPTp : p.a.tp = 0x418078 := hpa.symm ▸ hTp
  have hPOld0 : p.a.old = 0 := hpa.symm ▸ hOld0
  have hPOld : Mallocng.HeapWF p.a.E p.a.H := by rw [hPE, hPH]; exact frame.files.1.inv.1
  have hPrsp : p.a.caller.rsp = readerSp l ds0 - 96 := by
    rw [hpa]; exact (congrArg (fun r => Llama2c.word r 4) pre.1.1.symm).trans regs.rsp
  have hPinj : AllInjective p.a.caller.mem := by
    rw [hpa, ← pre.1.2]; exact frame.statics.rodata.inj
  have hfin : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom := by
    rcases hopRes.initialized.2.2 with ⟨hz, _, _⟩ | ⟨ho, ha, hf, hmem⟩
    · exact (nonNull (hopRes.same.trans hz)).elim
    · exact ⟨ho, ha, hf, hmem⟩
  have hexp : TimersExpired nom.store o.store := hopRes.times nonNull
  have deep := Deep.ofFopenOpened frame.cut0 frame.statics.top hPE hPOld hPTp hPrsp hPOld0 hPinj hfin hexp
  have deepXY : Deep (readerSp l ds0) x.machine.external y.machine.external := by
    rw [pre.1.2, ← hpa, ← store]; exact deep
  let sp := readerSp l ds0
  have hfl : 0x419000 + 2304 ≤ sp.toNat := frame.statics.floor
  have htop : sp.toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have keep (d : Nat) (lo : 1193 ≤ d) (hi : d ≤ 1705) :
      memLoad y.machine.external (sp - BitVec.ofNat 64 d) 8 =
        memLoad x.machine.external (sp - BitVec.ofNat 64 d) 8 := by
    have addr : (sp - BitVec.ofNat 64 d).toNat = sp.toNat - d := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply deepXY.load (by rw [addr]; omega)
    intro i hi'
    change i < 1 at hi'
    rw [addr]
    have hsp : sp.toNat = (readerSp l ds0).toNat := rfl
    exact ⟨by omega, by omega⟩
  have e1 : sp + 24 - 1729 = sp - BitVec.ofNat 64 1705 := by bv_omega
  have e2 : sp + 24 - 1217 = sp - BitVec.ofNat 64 1193 := by bv_omega
  constructor
  · change memLoad y.machine.external (sp + 24 - 1729) 8 = 0
    rw [e1, keep 1705 (by decide) (by decide), ← e1]; exact sentinels.first
  · change memLoad y.machine.external (sp + 24 - 1217) 8 = 0
    rw [e2, keep 1193 (by decide) (by decide), ← e2]; exact sentinels.second

end ProvableZdr.Llama2c.Parts.Checkpoint
