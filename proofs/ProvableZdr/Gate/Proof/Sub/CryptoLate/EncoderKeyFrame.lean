import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Contracts.Wire AttestEnc

/-- Compose the encoder's twelve memory frames. Each descriptor, CBOR payload,
and helper stack write stays below the saved key. -/
theorem encoder_keeps_key {a steps t h w} (path : DispatcherPath a steps t)
    (inv : Invariant installed (h ++ steps) t w) (solo : Solo pid1 a)
    (hrip : a.RIP = 0x402d7e) (hsp : a.regValue .rsp = 0x4479d0) (hbx : a.regValue .rbx = 0x44e040)
    (first : ∀ e ∈ steps, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8)
    (tRIP : t.RIP = 0x402eb8) (x : Nat) (lo : 0x451040 ≤ x) (v : UInt8)
    (read : Control.gateByte a x = some v) : Control.gateByte t x = some v := by
  have tstr_out : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat := by rw [tRIP]; decide
  -- 1. memset (0x402d7e → 0x402d96)
  obtain ⟨f1, r1, tail1, hcut1, _, rip1, p1, solo1, sp1, bx1, r14_1, fr1⟩ :=
    exec_memset_attest path inv solo hrip hsp (by rw [tRIP]; decide)
  have inv1 : Invariant installed ((h ++ f1 ++ [r1]) ++ tail1) t w := by simpa [hcut1, List.append_assoc] using inv
  -- 2. descriptor init + 14B prefix + call tstr (0x402d96 → 0x4063b0)
  obtain ⟨f2, c1, tail2, hcut2, _, _, _, rip2, p2, solo2, sp2, bx2, di2, si2, dx2, ptr2, cap2, cur2, ret2, _, fr2⟩ :=
    exec_init_hdr_to_call1 p1 inv1 solo1 rip1 sp1 r14_1 (by rw [tRIP]; decide)
  have inv2 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1]) ++ tail2) t w := by
    simpa [hcut2, List.append_assoc] using inv1
  -- 3. tstr("user_data", 9) len 14 → 24
  obtain ⟨f3, r3, tail3, hcut3, _, rip3, p3, solo3, sp3, bx3, al3, ptr3, cap3, cur3, _, _, fr3⟩ :=
    exec_tstr (src := 0x40724f) (count := 9) (len := 14) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1 p2 inv2 solo2 rip2 sp2 di2 si2 dx2
      ptr2 cap2 cur2 ret2 tstr_out
  have inv3 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3]) ++ tail3) t w := by
    simpa [hcut3, List.append_assoc] using inv2
  -- 4. null byte 0xf6 + len 24 → 25 + call tstr (0x402dfe → 0x4063b0)
  obtain ⟨f4, c2, tail4, hcut4, _, _, _, rip4, p4, solo4, sp4, bx4, di4, si4, dx4, ptr4, cap4, cur4, ret4, _, fr4⟩ :=
    exec_null_to_call2 p3 inv3 solo3 rip3 sp3 al3 ptr3 cap3 cur3 (by rw [tRIP]; decide)
  have inv4 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2]) ++ tail4) t w := by
    simpa [hcut4, List.append_assoc] using inv3
  -- 5. tstr("nonce", 5) len 25 → 31
  obtain ⟨f5, r5, tail5, hcut5, _, rip5, p5, solo5, sp5, bx5, al5, ptr5, cap5, cur5, _, _, fr5⟩ :=
    exec_tstr (src := 0x407258) (count := 5) (len := 25) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.1 p4 inv4 solo4 rip4 sp4 di4 si4 dx4
      ptr4 cap4 cur4 ret4 tstr_out
  have inv5 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5]) ++ tail5) t w := by
    simpa [hcut5, List.append_assoc] using inv4
  -- 6. setup nonce bstr (0x402e4c → 0x406520)
  have bx5' : r5.after.regValue .rbx = 0x44e040 := bx5.trans (bx4.trans (bx3.trans (bx2.trans (bx1.trans hbx))))
  obtain ⟨f6, c3, tail6, hcut6, _, _, _, rip6, p6, solo6, sp6, bx6, di6, si6, dx6, ret6, fr6⟩ :=
    exec_seg_to_call3 p5 inv5 solo5 rip5 sp5 bx5' al5 (by rw [tRIP]; decide)
  have inv6 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3]) ++ tail6) t w := by
    simpa [hcut6, List.append_assoc] using inv5
  have ptr6 : AttestWord c3.after 0x447a50 0x447bb0 := fun j hj => (fr6 _ (by omega)).trans (ptr5 j hj)
  have cap6 : AttestWord c3.after 0x447a58 0xa0 := fun j hj => (fr6 _ (by omega)).trans (cap5 j hj)
  have cur6 : AttestWord c3.after 0x447a60 (BitVec.ofNat 64 31) := fun j hj => (fr6 _ (by omega)).trans (cur5 j hj)
  -- 7. bstr(nonce, 32) len 31 → 65
  obtain ⟨f7, r7, tail7, hcut7, _, rip7, p7, solo7, sp7, bx7, al7, ptr7, cap7, cur7, _, _, _, fr7⟩ :=
    exec_bstr (src := 0x4510c0) (count := 32) (len := 31) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inr (by decide)) attest_memcpy_specs.2.2.1 p6 inv6 solo6 rip6 sp6 di6 si6 dx6
      ptr6 cap6 cur6 ret6 tstr_out
  have inv7 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7]) ++ tail7) t w := by
    simpa [hcut7, List.append_assoc] using inv6
  -- 8. setup public_key tstr (0x402e6d → 0x4063b0)
  obtain ⟨f8, c4, tail8, hcut8, _, _, _, rip8, p8, solo8, sp8, bx8, di8, si8, dx8, ret8, fr8⟩ :=
    exec_seg_to_call4 p7 inv7 solo7 rip7 sp7 al7 (by rw [tRIP]; decide)
  have inv8 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4]) ++ tail8) t w := by
    simpa [hcut8, List.append_assoc] using inv7
  have ptr8 : AttestWord c4.after 0x447a50 0x447bb0 := fun j hj => (fr8 _ (by omega)).trans (ptr7 j hj)
  have cap8 : AttestWord c4.after 0x447a58 0xa0 := fun j hj => (fr8 _ (by omega)).trans (cap7 j hj)
  have cur8 : AttestWord c4.after 0x447a60 (BitVec.ofNat 64 65) := fun j hj => (fr8 _ (by omega)).trans (cur7 j hj)
  -- 9. tstr("public_key", 10) len 65 → 76
  obtain ⟨f9, r9, tail9, hcut9, _, rip9, p9, solo9, sp9, bx9, al9, ptr9, cap9, cur9, _, _, fr9⟩ :=
    exec_tstr (src := 0x40725d) (count := 10) (len := 65) (by decide) (by decide) (.inr (by decide))
      (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.1 p8 inv8 solo8 rip8 sp8 di8 si8 dx8
      ptr8 cap8 cur8 ret8 tstr_out
  have inv9 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9]) ++ tail9) t w := by
    simpa [hcut9, List.append_assoc] using inv8
  -- 10. setup pk bstr (0x402e8e → 0x406520)
  obtain ⟨f10, c5, tail10, hcut10, _, _, _, rip10, p10, solo10, sp10, bx10, di10, si10, dx10, ret10, fr10⟩ :=
    exec_seg_to_call5 p9 inv9 solo9 rip9 sp9 al9 (by rw [tRIP]; decide)
  have inv10 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5]) ++ tail10) t w := by
    simpa [hcut10, List.append_assoc] using inv9
  have ptr10 : AttestWord c5.after 0x447a50 0x447bb0 := fun j hj => (fr10 _ (by omega)).trans (ptr9 j hj)
  have cap10 : AttestWord c5.after 0x447a58 0xa0 := fun j hj => (fr10 _ (by omega)).trans (cap9 j hj)
  have cur10 : AttestWord c5.after 0x447a60 (BitVec.ofNat 64 76) := fun j hj => (fr10 _ (by omega)).trans (cur9 j hj)
  -- 11. bstr(pk, 65) len 76 → 143
  obtain ⟨f11, r11, tail11, hcut11, _, rip11, p11, solo11, sp11, _, al11, _, _, _, _, _, _, fr11⟩ :=
    exec_bstr (src := 0x447ac8) (count := 65) (len := 76) (by decide) (by decide) (by decide) (.inl (by decide))
      (.inr (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.2 p10 inv10 solo10 rip10 sp10 di10 si10 dx10
      ptr10 cap10 cur10 ret10 tstr_out
  have inv11 : Invariant installed ((h ++ f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++ f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5] ++ f11 ++ [r11]) ++ tail11) t w := by
    simpa [hcut11, List.append_assoc] using inv10
  -- 12. final check 0x402eb0 → 0x402eb8
  have hsteps : steps = (f1 ++ [r1] ++ f2 ++ [c1] ++ f3 ++ [r3] ++ f4 ++ [c2] ++ f5 ++ [r5] ++ f6 ++ [c3] ++
      f7 ++ [r7] ++ f8 ++ [c4] ++ f9 ++ [r9] ++ f10 ++ [c5] ++ f11 ++ [r11]) ++ tail11 := by
    simp [hcut1, hcut2, hcut3, hcut4, hcut5, hcut6, hcut7, hcut8, hcut9, hcut10, hcut11, List.append_assoc]
  have noStop11 : ∀ e ∈ tail11, ∀ k, e.decision = .run k → e.before.RIP ≠ 0x402eb8 :=
    fun e he k hk => first e (by rw [hsteps]; exact List.mem_append_right _ he) k hk
  obtain ⟨_, _, _, frT⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload ProvableZdr.Gate.Proof.AttestEnc.exec_final_check) p11 inv11 solo11 rip11 sp11 al11 noStop11 tRIP
  rw [frT]
  apply fr11 x (by omega) (.inr (by omega)) (.inr (by omega)) v
  rw [fr10 x (by omega)]
  apply fr9 x (by omega) (.inr (by omega)) (.inr (by omega)) v
  rw [fr8 x (by omega)]
  apply fr7 x (by omega) (.inr (by omega)) (.inr (by omega)) v
  rw [fr6 x (by omega)]
  apply fr5 x (by omega) (.inr (by omega)) (.inr (by omega)) v
  rw [fr4 x (by omega) (.inr (by omega)) (by omega)]
  apply fr3 x (by omega) (.inr (by omega)) (.inr (by omega)) v
  rw [fr2 x (by omega) (.inr (by omega)) (.inr (by omega)),fr1 x (by omega) (.inr (by omega))]
  exact read

end ProvableZdr.Gate.Proof.Sub.CryptoLate
