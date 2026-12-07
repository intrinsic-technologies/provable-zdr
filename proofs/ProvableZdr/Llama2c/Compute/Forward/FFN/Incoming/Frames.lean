import ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming.View

namespace ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Heads.Layer
set_option maxRecDepth 18000

section
variable {v a : Regs} {m n : KernelData} (r : View v a m n)
include r

theorem View.beforeMatmul (pos q s) : beforeMatmul a n pos q s=beforeMatmul v m pos q s := by
  unfold Heads.Layer.beforeMatmul; rw [r.headWrites,r.qLayout,r.sp]
theorem View.projected (pos layer file q s) : projectedWrites a n pos layer file q s=projectedWrites v m pos layer file q s := by
  unfold projectedWrites; rw [r.beforeMatmul,r.matrix,r.x]
theorem View.beforeScale (pos layer file q s) : beforeScale a n pos layer file q s=beforeScale v m pos layer file q s := by
  unfold FFN.beforeScale; rw [r.projected,r.sp]
theorem View.normalized (pos layer file q s) : normalizedWrites a n pos layer file q s=normalizedWrites v m pos layer file q s := by
  unfold normalizedWrites; rw [r.beforeScale,r.out]
theorem View.hidden (pos layer file q s) : hiddenWrites a n pos layer file q s=hiddenWrites v m pos layer file q s := by
  unfold hiddenWrites; rw [r.normalized,r.qLayout,r.sp]
theorem View.pair (g u : Projection.Matrix) : SwiGLU.projectionWrites a g u=SwiGLU.projectionWrites v g u := by
  unfold SwiGLU.projectionWrites Projection.Hidden.gateWrites; change ([(word a 4+112,8)] ++ _) ++ _ = _; rw [r.sp]; rfl
theorem View.activated (pos layer file q s) : activatedWrites a n pos layer file q s=activatedWrites v m pos layer file q s := by
  unfold activatedWrites activationFrame; rw [r.hidden,r.mat,r.mat,r.pair,r.sp]
theorem View.downWrites (pos layer file q s hq hs) : downWrites a n pos layer file q s hq hs=downWrites v m pos layer file q s hq hs := by
  unfold FFN.downWrites; rw [r.activated,r.downLayout,r.sp]
theorem View.layer (pos layer file q s hq hs) : layerWrites a n pos layer file q s hq hs=layerWrites v m pos layer file q s hq hs := by
  unfold layerWrites; rw [r.downWrites,r.downMatrix,r.x]

theorem View.suffix (layer file q s hq hs) : layerSuffix a n layer file q s hq hs=layerSuffix v m layer file q s hq hs := by
  unfold layerSuffix downSuffix activatedSuffix; rw [r.downMatrix,r.x,r.downLayout,r.mat,r.mat,r.sp]

end
end ProvableZdr.Llama2c.Compute.Forward.FFN.Incoming
