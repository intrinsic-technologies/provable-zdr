import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.RunState.Constructor.Inputs
import ProvableZdr.Llama2c.RunState.Constructor.Ranges

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng

noncomputable def callAt (s : KernelState) : Call :=
  ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩

/-- Reconstruct the two arguments to the builder tail call from main's saved
    frame. All addresses below are relative to the running allocator's RSP. -/
theorem entryArgs {l ds} (h : Saved l .state ds) :
    let c := callAt (atPrefix l ds)
    c.rsp = reg (atPrefix l ds) .rsp ∧ word c.args 6 = c.rsp + 88 ∧ word c.args 7 = c.rsp + 224 := by
  let s := atPrefix l ds
  obtain ⟨main, _, _, _, inputs, position, _⟩ := h
  change reg s .rdi = _ ∧ reg s .rsi = _ at inputs
  change reg s .rsp + 8 = _ at position
  have sp : (callAt s).rsp = reg s .rsp := by simp only [callAt, Call.rsp, word, argsOf_get]; rfl
  have cfg : word (callAt s).args 6 = reg s .rsi := by simp only [callAt, word, argsOf_get]; rfl
  have obj : word (callAt s).args 7 = reg s .rdi := by simp only [callAt, word, argsOf_get]; rfl
  refine ⟨sp, ?_, ?_⟩
  · rw [cfg, inputs.2, ← position, sp]; bv_omega
  · rw [obj, inputs.1, ← position, sp]; bv_omega

/-- The allocator has its entire 1,184-byte scratch window, its 128-byte
    writable output object, and all seven decoded config words. -/
theorem entryMemory {l ds H} (cut : CutState l .state ds H) :
    let c := callAt (atPrefix l ds)
    Constructor.Layout c 1032 ∧ Calls.Window c.mem c.rsp 1184 1032 ∧
      Writable Img.code c.mem (word c.args 7) 128 ∧ Constructor.Config c c.mem ∧
      StackWords.Room 6 c ∧ c.rsp.toNat % 16 = 8 ∧ ∃ p n, (p,n) ∈ H.allocs := by
  let s := atPrefix l ds
  let c := callAt s
  let base := reg s .rsp + 8
  have slot : StateSlot l ds H s := cut.extra
  have win := slot.heap.window
  obtain ⟨sp, cfg, obj⟩ := entryArgs cut.saved
  change c.rsp = reg s .rsp at sp
  change word c.args 6 = c.rsp+88 at cfg
  change word c.args 7 = c.rsp+224 at obj
  have rel : (base+968)-976 = c.rsp := by dsimp only [base]; rw [sp]; bv_omega
  have sub : Calls.Window c.mem c.rsp 31736 1032 := by
    rw [← rel]; exact win.lower (d:=976) (by decide)
  have window := sub.shrink (below':=1184) (above':=1032) (by decide) (by decide)
  have deep := window.low
  have high := window.high
  have cfgNat : (word c.args 6).toNat = c.rsp.toNat + 88 :=
    cfg ▸ toNat_add_ofNat high (by decide : 88 < 1032)
  have objNat : (word c.args 7).toNat = c.rsp.toNat + 224 :=
    obj ▸ toNat_add_ofNat high (by decide : 224 < 1032)
  have layout : Constructor.Layout c 1032 := by
    constructor
    · exact ⟨by omega, by omega, by omega⟩
    all_goals omega
  have object : Writable Img.code c.mem (word c.args 7) 128 := by
    have pos : (base+968) - 752 = word c.args 7 := by dsimp only [base]; rw [obj, sp]; bv_omega
    rw [← pos]; exact win.writeAt (k:=752) (by decide) (by decide)
  have config : Constructor.Config c c.mem := by
    intro off value member
    have fits : off+4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member; omega
    rw [cfg, sp]
    have addr := toNat_add_ofNat slot.config.1.1 (by omega : off < 28)
    exact ⟨slot.config.1.sub (by omega) (by omega), slot.config.2 off value member⟩
  have aligned := slot.abi
  have pos := win.at_ (k:=976) (by decide)
  change ((base+968)-976).toNat = (base+968).toNat-976 at pos
  rw [rel] at pos
  change (base+968).toNat % 16 = 8 at aligned
  have low := win.low
  change 32712 ≤ (base+968).toNat at low
  have abi : c.rsp.toNat % 16 = 8 := by rw [pos]; omega
  refine ⟨layout, window, object, config, window.room c rfl rfl (by decide) (by decide), abi, ?_⟩
  obtain zero | ⟨n, owned⟩ := slot.weights.owns 9 (by decide)
  · exact (slot.weights.classifier zero).elim
  · exact ⟨_, n, owned⟩

end ProvableZdr.Llama2c.RunState.Machine
