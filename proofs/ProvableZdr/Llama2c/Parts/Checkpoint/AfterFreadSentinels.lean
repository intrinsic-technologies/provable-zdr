import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtell
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open ReaderFileFrame

/-- `fread` keeps `ReaderSentinels`.

    Proof: as for `afterFopenSentinels`, for `fread` (its destination is pinned by `dest`). -/
theorem afterFreadSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFreadSentinelsType l := by
  intro ds0 H0 fp H c v ds ds' x y t outer o rs frame sent pre file args regs entry post dest
    pre' ex atY noEntry store physical kernel
  obtain ⟨⟨_, mem⟩, ready⟩ := pre
  obtain ⟨nom, raw, elapsed, _⟩ := post
  have g := ReaderGeom.ofFrame frame
  have rsp : c.rsp = readerSp l ds0 - 96 := by
    change word c.args 4 = _; rw [args, regs.rsp]
  have fs : word c.args 53 = 0x418078 := args ▸ regs.fs
  have errno : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
    change memLoad c.mem (word c.args 53) 64 + 0x34 = _
    rw [fs, ← mem, frame.statics.tls.2]; decide
  have lo := g.spLo
  have s96 := g.spSub96
  have s48 := g.spSub48
  have s4096 := g.spSub4096
  have scratch : (c.rsp - 256).toNat = (readerSp l ds0).toNat - 352 := by
    have sub : (c.rsp - 256).toNat = c.rsp.toNat - 256 :=
      rsp_sub_toNat (k := 256) (by rw [rsp]; omega)
    rw [sub, rsp, s96]; omega
  have destWrite : ReaderCallWrite l ds0 fp (Fread.dst c, (Fread.size c).toNat) := by
    rcases dest with ⟨a,b⟩ | ab
    · exact .inl ⟨by dsimp only; omega,b⟩
    · exact .inr (.inl ab)
  have writes : ∀ w ∈ Frame.freadWrites c, ReaderCallWrite l ds0 fp w := by
    intro w hw
    simp only [Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact .inr (.inr (.inr (by rw [file])))
    · exact destWrite
    · exact .inr (.inr (.inl (by rw [errno])))
  have surv := Frame.timerFreadSurvives ready raw (by rw [rsp]; omega)
    (file ▸ g.fpLow) (g.writeLow destWrite) (fun w hw => by
      rw [fs, ← mem]
      exact g.inj.apart (by decide) (g.writeLow (writes w hw))
        (g.writeDisjData (by decide) (by decide) (writes w hw)))
  have result := surv.congr elapsed.memory.1 elapsed.memory.2.1
  rw [← mem, store] at result
  obtain ⟨_, win, _⟩ := frame.statics.window
  apply AfterFseekSentinels.carry sent
  intro d dlo dhi
  dsimp only
  have num := rsp_sub_toNat (a := readerSp l ds0 - 96) (k := d) (by omega)
  apply result.load (Frame.Mapped.of_readable (win.readAt (by omega) (by omega)))
  intro r hr
  apply g.inj.apart (win.readAt (k := d) (n := 1) (by omega) (by omega)).1 (g.writeLow (writes r hr))
  simp only [Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl (by dsimp only; omega)
  · rw [file]
    apply Mallocng.NumDisjoint.within _ ⟨Nat.le_refl _, Nat.le_refl _⟩ g.fpDisjStack.symm
    change (BitVec.ofNat 64 (readerStackBot l)).toNat ≤ _ ∧
      _ + 1 ≤ (BitVec.ofNat 64 (readerStackBot l)).toNat + _
    rw [g.stackBotNat]
    have := g.stackBotLe; have := g.spTopLeStackTop
    constructor <;> dsimp only <;> omega
  · have s104 := g.spAdd104
    rcases dest with ⟨a,_⟩ | ⟨a,_⟩ <;> exact .inl (by dsimp only; omega)
  · rw [errno]
    exact .inr (by change 0x4180ac + 4 ≤ _; dsimp only; omega)

end ProvableZdr.Llama2c.Parts.Checkpoint
