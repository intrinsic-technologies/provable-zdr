import ProvableZdr.Mallocng.AllocSlot.TryHead

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs X86Proofs.Lift
open ProvableZdr.Llama2c (word savedControls)

theorem TryKeeps.rsp {v w} (h : TryKeeps v w) : word w 4 = word v 4 :=
  congrArg (Value.get 64) (show w[4] = v[4] by apply h <;> decide)

theorem TryKeeps.cls {v w} (h : TryKeeps v w) : word w 14 = word v 14 :=
  congrArg (Value.get 64) (show w[14] = v[14] by apply h <;> decide)

theorem TryKeeps.ctx {v w} (h : TryKeeps v w) : word w 15 = word v 15 :=
  congrArg (Value.get 64) (show w[15] = v[15] by apply h <;> decide)

theorem TryKeeps.df {v w} (h : TryKeeps v w) : w[22] = v[22] := by apply h <;> decide

theorem TryKeeps.controls {v w} (h : TryKeeps v w) : savedControls w = savedControls v := by
  unfold savedControls; rw [h, h] <;> decide

end ProvableZdr.Mallocng.AllocSlot
