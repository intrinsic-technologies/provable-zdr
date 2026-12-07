import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenSentinels

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- A pure reader stretch keeps `ReaderSentinels`.

    Proof: Every range of `W` is in `[sp0 - 96, sp0 - 48)` or the transformer struct, away from `sp0 - 1705` and `sp0 - 1193`; `kept` and `timers` keep both bytes. -/
theorem ofKeptBytesSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.ofKeptBytesSentinelsType l := by
  intro ds0 H0 ph ds ds' s s' mid W frame h kept within timers
  intro _ _ _ _ _ _
  let sp := readerSp l ds0
  let top := (reg (atPrefix l ds0) .rsp + 24) + 968
  have slot : CheckpointSlot l ds0 H0 (atPrefix l ds0) := frame.cut0.extra
  have win : Llama2c.Calls.Window _ top 32712 56 := slot.locals.heap.window
  have eqSp : sp = top - 992 := by change reg _ .rsp = _; dsimp only [top]; bv_omega
  have addr : sp.toNat = top.toNat - 992 := by rw [eqSp]; exact win.at_ (k := 992) (by decide)
  have low := win.low
  have high := win.high
  obtain ⟨_, current, _⟩ := frame.statics.window
  apply AtFopenSentinels.keptSentinels h kept timers current.injective
    (show 1705 ≤ sp.toNat by omega) (show sp.toNat ≤ Memory.userLimit by omega)
  intro w hw
  change sp.toNat - 96 ≤ _ ∧ _
  rcases within w hw with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · change (sp - 96).toNat ≤ _ at lo
    change _ ≤ (sp - 48).toNat at hi
    have h96 : (sp - 96).toNat = sp.toNat - 96 := rsp_sub_toNat (k := 96) (by omega)
    rw [h96] at lo
    have h48 : (sp - 48).toNat = sp.toNat - 48 := rsp_sub_toNat (k := 48) (by omega)
    rw [h48] at hi
    omega
  · change (sp + 104).toNat ≤ _ at lo
    change _ ≤ (sp + 392).toNat at hi
    have room : sp.toNat + 393 ≤ Memory.userLimit := by omega
    have h104 : (sp + 104).toNat = sp.toNat + 104 := toNat_add_ofNat (i := 104) room (by decide)
    rw [h104] at lo
    have h392 : (sp + 392).toNat = sp.toNat + 392 := toNat_add_ofNat (i := 392) room (by decide)
    rw [h392] at hi
    omega

end ProvableZdr.Llama2c.Parts.Checkpoint
