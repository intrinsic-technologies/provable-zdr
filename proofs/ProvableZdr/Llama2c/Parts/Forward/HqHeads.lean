import ProvableZdr.Llama2c.Parts.Forward.HqHeads.Data
import ProvableZdr.Llama2c.Parts.Forward.HqHeads.Projection
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Layer-zero head layout and data. -/
theorem hqHeads {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (q : v.buffers.q ≠ 0) (sc : v.buffers.s ≠ 0) (null : v.buffers.hq = 0 ∨ v.buffers.hs = 0) :
    let a := v.activation
    ∀ r m, Entry.Started a.call r m a.pos a.token → KeptBytes a.call.mem m (Entry.writes a.call a.pos) →
      AttentionNorm.LayerWeights r m 0 → v.geometryAt m →
      AttentionNorm.HeadLayout r m 0 a.pos a.arrays.file a.arrays.q a.arrays.s ∧
      Heads.Data r m 0 a.pos a.arrays.file a.arrays.q a.arrays.s := by
  intro a r m start _ _ gm
  let top := LayerNorm.top v
  have model := LayerNorm.callModel v
  have frame := LayerNorm.callSp v
  have g := LayerNorm.geom v gm
  have loc := start.locals (frame.symm ▸ g.stack_region (n := 368) (by decide))
  have sp : word v.regs 4 = top - 3352 := v.selected.stack.trans (chatCaller_sp_eq v.entry)
  have xb : word r 3 = LayerNorm.statePtr v .xb := by
    rw [start.registers.out, model]
    change memLoad (memStore v.store (word v.regs 4 - 8) (ForwardSite.pc v.site))
      ((top - 888) + 144) 64 = memLoad v.store (((mainBase v.entry + 80) + 136) + 8) 64
    have tr : mainBase v.entry + 80 = top - 888 := by
      dsimp only [top, LayerNorm.top]; bv_omega
    rw [sp, tr, show top - 3352 - 8 = top - BitVec.ofNat 64 3360 by bv_omega,
      show top - 888 + 144 = top - BitVec.ofNat 64 744 by bv_omega,
      show top - 888 + 136 + 8 = top - BitVec.ofNat 64 744 by bv_omega]
    exact Musl.Fmt.load_store_apart' _ (geo.window.readAt (k := 744) (by decide) (by decide))
      (geo.window.apartAt (k := 744) (k' := 3360) (by decide) (by decide)
        (by decide) (by decide) (Or.inr (by decide)))
  have posLt : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  refine ⟨HqHeads.projection g q sc start frame model
    ((congrArg (fun x : Value => x.get 1) ForwardSite.df).trans v.selected.df) xb posLt, ?_⟩
  apply HqHeads.headData gm q sc start loc xb _ model posLt
  change Entry.sp a.call = top - 3848 + 128
  rw [frame]
  change top - 3720 = top - 3848 + 128
  bv_omega

end ProvableZdr.Llama2c.Parts.Forward
