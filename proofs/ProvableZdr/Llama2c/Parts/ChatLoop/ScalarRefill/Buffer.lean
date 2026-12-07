import ProvableZdr.Llama2c.ChatLoop.PipeFgets

namespace ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Llama2c.ChatLoop
attribute [local irreducible] X86Proofs.memStore

private theorem bv_sub_sub_f (x : Ptr) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem bufferApart {l entry inner mInner reader before answers uRet tRet e r pipe copied value}
    (p3 : ChatPersistent l entry reader.mem) (childRead : Uflow.Reader inner mInner reader)
    (hSlot32Eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472)
    (hReadFile : word reader.args 7 = stdin)
    (hSp10 : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440)
    (out : Prompt.ScalarReadOutcome l reader before answers uRet tRet e r pipe copied value) :
    ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites reader,
    Apart reader.mem (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2 := by
  have hLow := p3.window.low
  have hHi := p3.window.high
  have hSb := p3.layout.stackBase
  intro i hi _ w hw
  have hValLe : value.toNat ≤ 1024 := by
    have hOff := out.copy.offered; rw [out.buffers] at hOff
    simp only [LinuxUser.Pipe.peek, List.length_take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hOff
    have := out.copy.reported_le_copied; omega
  have hBufI : (ReadLine.buffer + BitVec.ofNat 64 i).toNat = (0x4177e8 : Ptr).toNat + i :=
    toNat_add_ofNat (a := 0x4177e8) (n := 1024) (by decide) (by omega)
  have hBTop : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
  have hInBuf : (stdin + 8 : Ptr).toNat + 16 ≤ (0x4177e8 : Ptr).toNat := by decide
  have hInBuf8 : (stdin + 8 : Ptr).toNat + 8 ≤ (0x4177e8 : Ptr).toNat := by decide
  simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
      rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
        change reader.rsp - BitVec.ofNat 64 64 = _; rw [childRead.stack, hSlot32Eq, bv_sub_sub_f]]
      exact p3.window.at_ (by decide : 3536 ≤ 32712)
    exact p3.window.injective.apart (by rw [hBufI]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [hBufI]; omega))
  · rw [hReadFile]
    exact p3.window.injective.apart (by rw [hBufI]; omega) (by decide) (.inr (Nat.le_trans hInBuf (by dsimp only; rw [hBufI]; exact Nat.le_add_right _ _)))
  · rw [hReadFile]
    exact p3.window.injective.apart (by rw [hBufI]; omega) (by decide) (.inr (Nat.le_trans hInBuf8 (by dsimp only; rw [hBufI]; exact Nat.le_add_right _ _)))
  · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
      have h1 : ReadReply.lastByte reader = inner.rsp - BitVec.ofNat 64 9 := by
        unfold ReadReply.lastByte; rw [childRead.dest, childRead.count]; bv_omega
      rw [h1, hSp10, bv_sub_sub_f]; exact p3.window.at_ (by decide : 3449 ≤ 32712)
    exact p3.window.injective.apart (by rw [hBufI]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [hBufI]; omega))

theorem cursorApart {l entry inner mInner reader before answers uRet tRet e r pipe copied value}
    (p3 : ChatPersistent l entry reader.mem) (childRead : Uflow.Reader inner mInner reader)
    (hSlot32Eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472)
    (hReadFile : word reader.args 7 = stdin)
    (hReadFs : word reader.args 53 = 0x418078)
    (out : Prompt.ScalarReadOutcome l reader before answers uRet tRet e r pipe copied value) :
    ∀ off ∈ [8, 16], ∀ w ∈ ReadReply.activeRanges true uRet tRet.external ++ [(word reader.args 7, 4)],
    Apart tRet.external (stdin + BitVec.ofNat 64 off) 8 w.1 w.2 := by
  have hLow := p3.window.low
  have hHi := p3.window.high
  have hSb := p3.layout.stackBase
  intro off hoff w hw
  have hOffVal : off = 8 ∨ off = 16 := by simp at hoff; exact hoff
  have hOffHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
    rcases hOffVal with rfl | rfl <;> decide
  have hOffErr : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ (0x4180ac : Ptr).toNat := by
    rcases hOffVal with rfl | rfl <;> decide
  have hOffIn4 : stdin.toNat + 4 ≤ (stdin + BitVec.ofNat 64 off).toNat := by
    rcases hOffVal with rfl | rfl <;> decide
  have pT := p3.afterScalarRead out (fun u hu => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
    have hq := q.1.isLt
    have eq : StackWords.slot reader q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * q.1.val) := by
      unfold StackWords.slot; rw [childRead.stack, hSlot32Eq, bv_sub_sub_f]
    have sf := p3.belowChatSp_facts (w := (StackWords.slot reader q.1, 8)) (k := 3472 + 8 * q.1.val) (by omega) (by omega) (by dsimp only; omega) eq
    exact ⟨sf.1, sf.2.1, sf.2.2.1⟩)
  have hLinkEq : word uRet 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    rw [out.saved.sp, childRead.stack, hSlot32Eq]; change _ - BitVec.ofNat 64 56 - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f, bv_sub_sub_f]
  have hLinkNat : (word uRet 4 - 8).toNat = (mainBase entry + 968).toNat - 3536 := by rw [hLinkEq]; exact pT.window.at_ (by decide : 3536 ≤ 32712)
  have hLink16Nat : (word uRet 4 - 8 - 16).toNat = (mainBase entry + 968).toNat - 3552 := by
    rw [hLinkEq]; change (_ - BitVec.ofNat 64 16).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3552 ≤ 32712)
  have hLink32Nat : (word uRet 4 - 8 - 32).toNat = (mainBase entry + 968).toNat - 3568 := by
    rw [hLinkEq]; change (_ - BitVec.ofNat 64 32).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3568 ≤ 32712)
  have hFsU : word uRet 53 = 0x418078 := (congrArg Prod.fst out.saved.controls).trans hReadFs
  have hErrnoU : Musl.errnoSlot (ReadReply.spilled true uRet tRet.external) (word uRet 53) = 0x4180ac := by
    have kSp : KeptBytes tRet.external (ReadReply.spilled true uRet tRet.external) [(word uRet 4 - 8, 8)] := KeptBytes.store ..
    have hLoadFs : memLoad (ReadReply.spilled true uRet tRet.external) 0x418078 64 = memLoad tRet.external 0x418078 64 := by
      apply kSp.load (by decide); intro z hz; obtain rfl := List.mem_singleton.mp hz
      have hFsHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
      exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
    unfold Musl.errnoSlot; rw [hFsU, hLoadFs, pT.errno.2.1]; decide
  rcases List.mem_append.mp hw with hA | hIn
  · unfold ReadReply.activeRanges at hA
    split at hA
    · unfold ReadReply.normalizerRanges at hA; rw [hErrnoU] at hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
      · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
      · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
      · exact pT.window.injective.apart (by omega) (by decide) (.inl (by dsimp only; omega))
    · obtain rfl := List.mem_singleton.mp hA
      exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
  · obtain rfl := List.mem_singleton.mp hIn
    rw [hReadFile]
    exact pT.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))

end ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
