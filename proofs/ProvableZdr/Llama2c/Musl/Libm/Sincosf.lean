import ProvableZdr.Llama2c.Musl.Libm.Sincosf.Invocations

namespace ProvableZdr.Llama2c.Musl.Libm.Sincosf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.sincosf

set_option maxRecDepth 12000

variable {img : Image KernelData} {π : Placement} (look : Lookups img π)

private abbrev FrameAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v m, Ready img.code π c v m → Blocks.Run img (post c) n ⟨"sincosf", b, 0, ⟨v, body, m⟩, []⟩

private abbrev SmallAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v m, Ready img.code π c v m → RemPio2f.small v →
    Blocks.Run img (post c) n ⟨"sincosf", b, 0, ⟨v, body, m⟩, []⟩

private def finiteBits (v : Regs) : Prop :=
  (BitVec.setWidth 32 (Value.get 64 v[0])).toNat ≤ 0x4dc90fda

private abbrev FiniteAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v m, Ready img.code π c v m → RemPio2f.small v → finiteBits v →
    Blocks.Run img (post c) n ⟨"sincosf", b, 0, ⟨v, body, m⟩, []⟩

private theorem finite_branch {v : Regs} (h : finiteBits v) :
    let x := BitVec.setWidth 32 (Value.get 64 v[0])
    ((cmpSpec x 0x7f7fffff).CF || (cmpSpec x 0x7f7fffff).ZF) = true := by
  let x := BitVec.setWidth 32 (Value.get 64 v[0])
  change x.toNat ≤ 0x4dc90fda at h
  have lt : x.toNat < 0x7f7fffff := by omega
  change (decide (x.toNat < 0x7f7fffff) || _) = true
  simp [lt]

private theorem addrM8 (c : Call) : slot c 72 - 8 = slot c 80 := by unfold slot; bv_omega
private theorem addr8 (c : Call) : slot c 72 + 8 = slot c 64 := by unfold slot; bv_omega
private theorem addr24 (c : Call) : slot c 72 + 24 = slot c 48 := by unfold slot; bv_omega
private theorem addr40 (c : Call) : slot c 72 + 40 = slot c 32 := by unfold slot; bv_omega
private theorem addr48 (c : Call) : slot c 72 + 48 = slot c 24 := by unfold slot; bv_omega
private theorem addr56 (c : Call) : slot c 72 + 56 = slot c 16 := by unfold slot; bv_omega
private theorem addr64 (c : Call) : slot c 72 + 64 = slot c 8 := by unfold slot; bv_omega
private theorem addr72 (c : Call) : slot c 72 + 72 = slot c 0 := by unfold slot; bv_omega
private theorem addr80 (c : Call) : slot c 72 + 80 = c.rsp + 8 := by unfold slot; bv_omega

include look

private theorem at5 : FrameAt (π := π) (img := img) 5 (b5 π) 6 := by
  intro c v m h
  apply Blocks.block look.self (b := 5) (k := 6) (n := 0) (by decide : max 1 (counts 5).length ≤ 6)
  rw [Thread.blockStep_enter look.self, b5_eval]
  have r32 := h.memory.total.readable (h.rstack (d := 32) (n := 8) (by decide) (by decide))
  have r24 := h.memory.total.readable (h.rstack (d := 24) (n := 8) (by decide) (by decide))
  have r16 := h.memory.total.readable (h.rstack (d := 16) (n := 8) (by decide) (by decide))
  have r8 := h.memory.total.readable (h.rstack (d := 8) (n := 8) (by decide) (by decide))
  have r0 := h.memory.total.readable (h.rstack (d := 0) (n := 8) (by decide) (by decide))
  simp only [h.sp, addr40, addr48, addr56, addr64, addr72, addr80, r32, r24, r16, r8, r0,
    h.memory.load32 h.toMemPre, h.memory.load24 h.toMemPre, h.memory.load16 h.toMemPre,
    h.memory.load8 h.toMemPre, h.memory.load0 h.toMemPre, h.ret.2, and_self, ↓reduceIte,
    Thread.transfer_returned, Thread.ret_nil]
  exact ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, h.r13, rfl, h.r15, h.controls⟩⟩, h.memory.total, h.mask⟩

private theorem at46 : FrameAt (π := π) (img := img) 46 (b46 π) 11 := by
  intro c v m h
  apply Blocks.block look.self (b := 46) (k := 5) (n := 6) (by decide : max 1 (counts 46).length ≤ 5)
  rw [Thread.blockStep_enter look.self, b46_eval]
  simp only [h.memory.total.readable h.consts.ro28, h.consts.align28, h.bp, h.memory.total.writable h.sinWrite, h.bx, h.memory.total.writable h.cosWrite, readable_memStore_iff, writable_memStore_iff, and_self, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next (((h.memory).storeSin h.toMemPre _).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at47 : FrameAt (π := π) (img := img) 47 (b47 π) 13 := by
  intro c v m h
  apply Blocks.block look.self (b := 47) (k := 7) (n := 6) (by decide : max 1 (counts 47).length ≤ 7)
  rw [Thread.blockStep_enter look.self, b47_eval]
  simp only [h.memory.total.readable h.consts.ro29, h.bp, h.memory.total.writable h.sinWrite, h.bx, h.memory.total.writable h.cosWrite, writable_memStore_iff, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next (((h.memory).storeSin h.toMemPre _).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at48 : FrameAt (π := π) (img := img) 48 (b48 π) 10 := by
  intro c v m h
  apply Blocks.block look.self (b := 48) (k := 4) (n := 6) (by decide : max 1 (counts 48).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b48_eval]
  simp only [h.memory.total.readable h.consts.ro30, h.consts.align30, h.bp, h.memory.total.writable h.sinWrite, h.bx, h.memory.total.writable h.cosWrite, writable_memStore_iff, and_self, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next (((h.memory).storeSin h.toMemPre _).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at45 : FrameAt (π := π) (img := img) 45 (b45 π) 9 := by
  intro c v m h
  apply Blocks.block look.self (b := 45) (k := 3) (n := 6) (by decide : max 1 (counts 45).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b45_eval]
  simp only [h.bp, h.memory.total.writable h.sinWrite, h.bx, h.memory.total.writable h.cosWrite, writable_memStore_iff, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next (((h.memory).storeSin h.toMemPre _).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at44 : FrameAt (π := π) (img := img) 44 (b44 π) 12 := by
  intro c v m h
  apply Blocks.block look.self (b := 44) (k := 2) (n := 10) (by decide : max 1 (counts 44).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b44_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b48 π) rfl
    refine at48 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b45 π) rfl
    apply Blocks.Run.mono (n := 9) (bound := by decide)
    refine at45 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at43 : FrameAt (π := π) (img := img) 43 (b43 π) 15 := by
  intro c v m h
  apply Blocks.block look.self (b := 43) (k := 2) (n := 13) (by decide : max 1 (counts 43).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b43_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b47 π) rfl
    refine at47 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b44 π) rfl
    apply Blocks.Run.mono (n := 12) (bound := by decide)
    refine at44 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at42 : FrameAt (π := π) (img := img) 42 (b42 π) 19 := by
  intro c v m h
  apply Blocks.block look.self (b := 42) (k := 4) (n := 15) (by decide : max 1 (counts 42).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b42_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b46 π) rfl
    apply Blocks.Run.mono (n := 11) (bound := by decide)
    refine at46 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b43 π) rfl
    refine at43 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at41 : FrameAt (π := π) (img := img) 41 (b41 π) 40 := by
  intro c v m h
  apply Blocks.block look.self (b := 41) (k := 3) (n := 37) (by decide : max 1 (counts 41).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b41_eval]
  simp only [h.sp, addr24, h.memory.total.readable (h.rstack (d := 48) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 42) (body := b42 π) (pc := π.pc code 130) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at42 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.memory, h.returnPc 130 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at40 : FrameAt (π := π) (img := img) 40 (b40 π) 63 := by
  intro c v m h
  apply Blocks.block look.self (b := 40) (k := 3) (n := 60) (by decide : max 1 (counts 40).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b40_eval]
  simp only [h.sp, addr24, h.memory.total.readable (h.rstack (d := 48) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 41) (body := b41 π) (pc := π.pc code 127) ?site h.consts.sindf (Sindf.within look.sindf) look.self rfl (at41 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.memory, h.returnPc 127 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at39 : SmallAt (π := π) (img := img) 39 (b39 π) 110 := by
  intro c v m h hsmall
  apply Blocks.block look.self (b := 39) (k := 2) (n := 108) (by decide : max 1 (counts 39).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b39_eval]
  simp only [h.sp, addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), addr24, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine remCall (c := c) (j := 40) (body := b40 π) (pc := π.pc code 124) ?site ?out ?small look rfl (at40 look c)
  case out => rfl
  case small => exact hsmall
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.memory, h.returnPc 124 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at37 : FiniteAt (π := π) (img := img) 37 (b37 π) 112 := by
  intro c v m h hsmall hfinite
  apply Blocks.block look.self (b := 37) (k := 2) (n := 110) (by decide : max 1 (counts 37).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b37_eval]
  try extract_lets
  rw [ite_eq_left (finite_branch hfinite)]
  apply Blocks.go look.self (body := b39 π) rfl
  refine at39 look c _ _ (h.next h.memory rfl rfl rfl rfl rfl ?_) hsmall
  scalar_controls v

private theorem at10 : FrameAt (π := π) (img := img) 10 (b10 π) 8 := by
  intro c v m h
  apply Blocks.block look.self (b := 10) (k := 2) (n := 6) (by decide : max 1 (counts 10).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b10_eval]
  simp only [h.bx, h.memory.total.writable h.cosWrite, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next ((h.memory).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at9 : FrameAt (π := π) (img := img) 9 (b9 π) 30 := by
  intro c v m h
  apply Blocks.block look.self (b := 9) (k := 4) (n := 26) (by decide : max 1 (counts 9).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b9_eval]
  simp only [h.sp, addr8, h.memory.total.readable (h.rstack (d := 64) (n := 8) (by decide) (by decide)), h.bp, h.memory.total.writable h.sinWrite, addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 10) (body := b10 π) (pc := π.pc code 38) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at10 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSin h.toMemPre _, h.returnPc 38 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at8 : FrameAt (π := π) (img := img) 8 (b8 π) 53 := by
  intro c v m h
  apply Blocks.block look.self (b := 8) (k := 3) (n := 50) (by decide : max 1 (counts 8).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b8_eval]
  simp only [h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 9) (body := b9 π) (pc := π.pc code 34) ?site h.consts.sindf (Sindf.within look.sindf) look.self rfl (at9 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 34 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at36 : FrameAt (π := π) (img := img) 36 (b36 π) 55 := by
  intro c v m h
  apply Blocks.block look.self (b := 36) (k := 2) (n := 53) (by decide : max 1 (counts 36).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b36_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro24, ↓reduceIte]
  apply Blocks.go look.self (body := b8 π) rfl
  refine at8 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at35 : FrameAt (π := π) (img := img) 35 (b35 π) 55 := by
  intro c v m h
  apply Blocks.block look.self (b := 35) (k := 2) (n := 53) (by decide : max 1 (counts 35).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b35_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro23, ↓reduceIte]
  apply Blocks.go look.self (body := b8 π) rfl
  refine at8 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at34 : FrameAt (π := π) (img := img) 34 (b34 π) 57 := by
  intro c v m h
  apply Blocks.block look.self (b := 34) (k := 2) (n := 55) (by decide : max 1 (counts 34).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b34_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b36 π) rfl
    refine at36 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b35 π) rfl
    refine at35 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at17 : FrameAt (π := π) (img := img) 17 (b17 π) 8 := by
  intro c v m h
  apply Blocks.block look.self (b := 17) (k := 2) (n := 6) (by decide : max 1 (counts 17).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b17_eval]
  simp only [h.bx, h.memory.total.writable h.cosWrite, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next ((h.memory).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at16 : FrameAt (π := π) (img := img) 16 (b16 π) 32 := by
  intro c v m h
  apply Blocks.block look.self (b := 16) (k := 4) (n := 28) (by decide : max 1 (counts 16).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b16_eval]
  simp only [h.sp, addr8, h.memory.total.readable (h.rstack (d := 64) (n := 8) (by decide) (by decide)), h.bp, h.memory.total.writable h.sinWrite, addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 17) (body := b17 π) (pc := π.pc code 58) ?site h.consts.sindf (Sindf.within look.sindf) look.self rfl (at17 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSin h.toMemPre _, h.returnPc 58 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at33 : FrameAt (π := π) (img := img) 33 (b33 π) 34 := by
  intro c v m h
  apply Blocks.block look.self (b := 33) (k := 2) (n := 32) (by decide : max 1 (counts 33).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b33_eval]
  try extract_lets
  simp only [h.memory.total.readable h.consts.ro22, h.consts.align22, and_self, ↓reduceIte]
  apply Blocks.go look.self (body := b16 π) rfl
  refine at16 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at32 : FrameAt (π := π) (img := img) 32 (b32 π) 56 := by
  intro c v m h
  apply Blocks.block look.self (b := 32) (k := 4) (n := 52) (by decide : max 1 (counts 32).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b32_eval]
  simp only [h.mask, h.memory.total.readable h.consts.ro20, h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 33) (body := b33 π) (pc := π.pc code 108) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at33 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 108 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at31 : FrameAt (π := π) (img := img) 31 (b31 π) 9 := by
  intro c v m h
  apply Blocks.block look.self (b := 31) (k := 3) (n := 6) (by decide : max 1 (counts 31).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b31_eval]
  simp only [h.memory.total.readable h.consts.ro19, h.consts.align19, h.bx, h.memory.total.writable h.cosWrite, and_self, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next ((h.memory).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at30 : FrameAt (π := π) (img := img) 30 (b30 π) 33 := by
  intro c v m h
  apply Blocks.block look.self (b := 30) (k := 4) (n := 29) (by decide : max 1 (counts 30).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b30_eval]
  simp only [h.sp, addr8, h.memory.total.readable (h.rstack (d := 64) (n := 8) (by decide) (by decide)), h.bp, h.memory.total.writable h.sinWrite, addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 31) (body := b31 π) (pc := π.pc code 101) ?site h.consts.sindf (Sindf.within look.sindf) look.self rfl (at31 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSin h.toMemPre _, h.returnPc 101 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at29 : FrameAt (π := π) (img := img) 29 (b29 π) 55 := by
  intro c v m h
  apply Blocks.block look.self (b := 29) (k := 4) (n := 51) (by decide : max 1 (counts 29).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b29_eval]
  simp only [h.mask, h.memory.total.readable h.consts.ro16, h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 30) (body := b30 π) (pc := π.pc code 97) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at30 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 97 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at28 : FrameAt (π := π) (img := img) 28 (b28 π) 58 := by
  intro c v m h
  apply Blocks.block look.self (b := 28) (k := 2) (n := 56) (by decide : max 1 (counts 28).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b28_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b32 π) rfl
    refine at32 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b29 π) rfl
    apply Blocks.Run.mono (n := 55) (bound := by decide)
    refine at29 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at27 : FrameAt (π := π) (img := img) 27 (b27 π) 62 := by
  intro c v m h
  apply Blocks.block look.self (b := 27) (k := 4) (n := 58) (by decide : max 1 (counts 27).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b27_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.self (body := b34 π) rfl
    apply Blocks.Run.mono (n := 57) (bound := by decide)
    refine at34 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b28 π) rfl
    refine at28 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at26 : FiniteAt (π := π) (img := img) 26 (b26 π) 114 := by
  intro c v m h hsmall hfinite
  apply Blocks.block look.self (b := 26) (k := 2) (n := 112) (by decide : max 1 (counts 26).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b26_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b37 π) rfl
    refine at37 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_) hsmall hfinite
    scalar_controls v
  · apply Blocks.go look.self (body := b27 π) rfl
    apply Blocks.Run.mono (n := 62) (bound := by decide)
    refine at27 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at24 : FrameAt (π := π) (img := img) 24 (b24 π) 10 := by
  intro c v m h
  apply Blocks.block look.self (b := 24) (k := 4) (n := 6) (by decide : max 1 (counts 24).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b24_eval]
  simp only [h.memory.total.readable h.consts.ro14, h.bx, h.memory.total.writable h.cosWrite, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next ((h.memory).storeCos h.toMemPre _) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at23 : FrameAt (π := π) (img := img) 23 (b23 π) 34 := by
  intro c v m h
  apply Blocks.block look.self (b := 23) (k := 6) (n := 28) (by decide : max 1 (counts 23).length ≤ 6)
  rw [Thread.blockStep_enter look.self, b23_eval]
  simp only [h.memory.total.readable h.consts.ro12, h.sp, addr8, h.memory.total.readable (h.rstack (d := 64) (n := 8) (by decide) (by decide)), h.bp, h.memory.total.writable h.sinWrite, addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 24) (body := b24 π) (pc := π.pc code 79) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at24 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSin h.toMemPre _, h.returnPc 79 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at22 : FrameAt (π := π) (img := img) 22 (b22 π) 57 := by
  intro c v m h
  apply Blocks.block look.self (b := 22) (k := 3) (n := 54) (by decide : max 1 (counts 22).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b22_eval]
  simp only [h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 23) (body := b23 π) (pc := π.pc code 73) ?site h.consts.sindf (Sindf.within look.sindf) look.self rfl (at23 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 73 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at25 : FrameAt (π := π) (img := img) 25 (b25 π) 59 := by
  intro c v m h
  apply Blocks.block look.self (b := 25) (k := 2) (n := 57) (by decide : max 1 (counts 25).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b25_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro15, ↓reduceIte]
  apply Blocks.go look.self (body := b22 π) rfl
  refine at22 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at21 : FrameAt (π := π) (img := img) 21 (b21 π) 59 := by
  intro c v m h
  apply Blocks.block look.self (b := 21) (k := 2) (n := 57) (by decide : max 1 (counts 21).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b21_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro10, ↓reduceIte]
  apply Blocks.go look.self (body := b22 π) rfl
  refine at22 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at20 : FrameAt (π := π) (img := img) 20 (b20 π) 62 := by
  intro c v m h
  apply Blocks.block look.self (b := 20) (k := 3) (n := 59) (by decide : max 1 (counts 20).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b20_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b25 π) rfl
    refine at25 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b21 π) rfl
    refine at21 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at19 : FrameAt (π := π) (img := img) 19 (b19 π) 33 := by
  intro c v m h
  apply Blocks.block look.self (b := 19) (k := 1) (n := 32) (by decide : max 1 (counts 19).length ≤ 1)
  rw [Thread.blockStep_enter look.self, b19_eval]
  try extract_lets
  apply Blocks.go look.self (body := b16 π) rfl
  refine at16 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at18 : FrameAt (π := π) (img := img) 18 (b18 π) 56 := by
  intro c v m h
  apply Blocks.block look.self (b := 18) (k := 5) (n := 51) (by decide : max 1 (counts 18).length ≤ 5)
  rw [Thread.blockStep_enter look.self, b18_eval]
  simp only [h.mask, h.memory.total.readable h.consts.ro8, h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 19) (body := b19 π) (pc := π.pc code 65) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at19 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 65 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at15 : FrameAt (π := π) (img := img) 15 (b15 π) 34 := by
  intro c v m h
  apply Blocks.block look.self (b := 15) (k := 2) (n := 32) (by decide : max 1 (counts 15).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b15_eval]
  try extract_lets
  simp only [h.memory.total.readable h.consts.ro6, h.consts.align6, and_self, ↓reduceIte]
  apply Blocks.go look.self (body := b16 π) rfl
  refine at16 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at14 : FrameAt (π := π) (img := img) 14 (b14 π) 57 := by
  intro c v m h
  apply Blocks.block look.self (b := 14) (k := 5) (n := 52) (by decide : max 1 (counts 14).length ≤ 5)
  rw [Thread.blockStep_enter look.self, b14_eval]
  simp only [h.mask, h.memory.total.readable h.consts.ro4, h.sp, addr8, h.memory.total.writable (h.wstack (d := 64) (n := 8) (by decide) (by decide)), addrM8, h.memory.total.writable (h.wstack (d := 80) (n := 8) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  rw [Thread.transfer_call_fn]
  refine polyCall (c := c) (j := 15) (body := b15 π) (pc := π.pc code 53) ?site h.consts.cosdf (Cosdf.within look.cosdf) look.self rfl (at15 look c)
  case site =>
    refine ⟨h.toPre, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (h.memory).storeSlot h.toMemPre (d := 64) _ (by decide) (by decide), h.returnPc 53 (by decide)⟩
    all_goals first | rfl | exact h.bx | exact h.bp | exact h.r13 | exact h.r15 | exact h.controls | (apply Eq.trans _ h.controls; scalar_controls v)

private theorem at13 : FrameAt (π := π) (img := img) 13 (b13 π) 59 := by
  intro c v m h
  apply Blocks.block look.self (b := 13) (k := 2) (n := 57) (by decide : max 1 (counts 13).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b13_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b18 π) rfl
    apply Blocks.Run.mono (n := 56) (bound := by decide)
    refine at18 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b14 π) rfl
    refine at14 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at12 : FrameAt (π := π) (img := img) 12 (b12 π) 65 := by
  intro c v m h
  apply Blocks.block look.self (b := 12) (k := 3) (n := 62) (by decide : max 1 (counts 12).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b12_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go look.self (body := b20 π) rfl
    refine at20 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b13 π) rfl
    apply Blocks.Run.mono (n := 59) (bound := by decide)
    refine at13 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at11 : FiniteAt (π := π) (img := img) 11 (b11 π) 117 := by
  intro c v m h hsmall hfinite
  apply Blocks.block look.self (b := 11) (k := 3) (n := 114) (by decide : max 1 (counts 11).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b11_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b26 π) rfl
    refine at26 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_) hsmall hfinite
    scalar_controls v
  · apply Blocks.go look.self (body := b12 π) rfl
    apply Blocks.Run.mono (n := 65) (bound := by decide)
    refine at12 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at7 : FrameAt (π := π) (img := img) 7 (b7 π) 56 := by
  intro c v m h
  apply Blocks.block look.self (b := 7) (k := 3) (n := 53) (by decide : max 1 (counts 7).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b7_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.go look.self (body := b8 π) rfl
  refine at8 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at4 : FrameAt (π := π) (img := img) 4 (b4 π) 10 := by
  intro c v m h
  apply Blocks.block look.self (b := 4) (k := 4) (n := 6) (by decide : max 1 (counts 4).length ≤ 4)
  rw [Thread.blockStep_enter look.self, b4_eval]
  simp only [h.bp, h.memory.total.writable h.sinWrite, h.bx, h.memory.total.writable h.cosWrite, h.sp, addr24, h.memory.total.writable (h.wstack (d := 48) (n := 4) (by decide) (by decide)), writable_memStore_iff, ↓reduceIte]
  apply Blocks.go look.self (body := b5 π) rfl
  refine at5 look c _ _ (h.next ((((h.memory).storeSin h.toMemPre _).storeCos h.toMemPre _).storeSlot h.toMemPre (d := 48) _ (by decide) (by decide)) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at6 : FrameAt (π := π) (img := img) 6 (b6 π) 12 := by
  intro c v m h
  apply Blocks.block look.self (b := 6) (k := 2) (n := 10) (by decide : max 1 (counts 6).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b6_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro1, ↓reduceIte]
  apply Blocks.go look.self (body := b4 π) rfl
  refine at4 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at3 : FrameAt (π := π) (img := img) 3 (b3 π) 12 := by
  intro c v m h
  apply Blocks.block look.self (b := 3) (k := 2) (n := 10) (by decide : max 1 (counts 3).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b3_eval]
  try extract_lets
  simp only [h.mask, h.memory.total.readable h.consts.ro0, ↓reduceIte]
  apply Blocks.go look.self (body := b4 π) rfl
  refine at4 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
  scalar_controls v

private theorem at2 : FrameAt (π := π) (img := img) 2 (b2 π) 15 := by
  intro c v m h
  apply Blocks.block look.self (b := 2) (k := 3) (n := 12) (by decide : max 1 (counts 2).length ≤ 3)
  rw [Thread.blockStep_enter look.self, b2_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b6 π) rfl
    refine at6 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b3 π) rfl
    refine at3 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

private theorem at1 : FrameAt (π := π) (img := img) 1 (b1 π) 58 := by
  intro c v m h
  apply Blocks.block look.self (b := 1) (k := 2) (n := 56) (by decide : max 1 (counts 1).length ≤ 2)
  rw [Thread.blockStep_enter look.self, b1_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go look.self (body := b7 π) rfl
    refine at7 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v
  · apply Blocks.go look.self (body := b2 π) rfl
    apply Blocks.Run.mono (n := 15) (bound := by decide)
    refine at2 look c _ _ (h.next (h.memory) rfl rfl rfl rfl rfl ?_)
    scalar_controls v

theorem within : SatisfiesWithin img "sincosf" (spec img.code π) (fun _ => 129) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩, p⟩
  let t : Thread KernelData := ⟨"sincosf", 0, 0, ⟨c.args, b0 π, c.mem⟩, []⟩
  have run : Blocks.Run img (post c) 129 t := by
    apply Blocks.block look.self (b := 0) (k := 12) (n := 117) (by decide : max 1 (counts 0).length ≤ 12)
    rw [Thread.blockStep_enter look.self, b0_eval]
    have w8 : Writable img.code c.mem (Value.get 64 c.args[4] - 8) 8 := p.wstack (d := 8) (by decide) (by decide)
    have w16 : Writable img.code c.mem (Value.get 64 c.args[4] - 16) 8 := p.wstack (d := 16) (by decide) (by decide)
    have w24 : Writable img.code c.mem (Value.get 64 c.args[4] - 24) 8 := p.wstack (d := 24) (by decide) (by decide)
    have w32 : Writable img.code c.mem (Value.get 64 c.args[4] - 32) 8 := p.wstack (d := 32) (by decide) (by decide)
    simp only [w8, w16, w24, w32, writable_memStore_iff, ↓reduceIte]
    apply Blocks.branch
    · apply Blocks.go look.self (body := b11 π) rfl
      refine at11 look c _ _ ⟨p, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩ p.smallArg ?finite
      · exact KeptBytes.refl ..
      case finite =>
        change (BitVec.setWidth 32 (BitVec.setWidth 64 (movdSpec 32 32 (Value.get 128 c.args[23]) &&& 0x7fffffff))).toNat ≤ 0x4dc90fda
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        exact p.smallArg
    · apply Blocks.go look.self (body := b1 π) rfl
      apply Blocks.Run.mono (n := 58) (bound := by decide)
      refine at1 look c _ _ ⟨p, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      exact KeptBytes.refl ..
  obtain ⟨o, exec, result⟩ := run
  refine ⟨t, o, ?_, exec, result⟩
  rw [Thread.enterFn_of_func look.self, Thread.enter_of_func look.self]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.Sincosf
