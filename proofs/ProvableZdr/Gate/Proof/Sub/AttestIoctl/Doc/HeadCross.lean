import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadTake
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)


theorem Env.Ok.decAt {E : Env} (ok : E.Ok) {h x}
    (machine : Control.MachineControl h x) (sel : Control.selected x) (mem : Mem E x)
    {p : Nat} (pos : PosAt E x p) (lt : p < 2^64) : DecAt x E.d E.b E.raw p := by
  have := ok.bEnd
  refine ⟨word_of_attest machine sel (by omega) (ok.buf_word mem),
    word_of_attest machine sel (by omega) (ok.len_word mem),
    word_of_attest machine sel lt pos, ok.strict mem, ?_⟩
  exact bytesAt_same machine sel (fun j hj => ok.fixed mem (.inr (.inr ⟨by omega, by omega⟩)))
    ok.dec.2.2.2.2

/-- Cross the two-, four- or eight-byte take CALL using its checked slice and stack frame. -/
theorem after_take {E : Env} (ok : E.Ok) {x y : KernelState} {h} (t : TS)
    (m : Control.MachineControl h x) (on : Control.selected x) (pre : (HPos.lc t).holds E x)
    (saved : CalleeSaved x y) (si : y.regValue .rsi = x.regValue .rsi) (rel : Take.TakeR x y)
    (rip : y.RIP = x.RIP + 5) : (HPos.a0 t).holds E y := by
  obtain ⟨pc, com, ⟨sp, «slots»⟩, ⟨hp, pos, major, ai, n6, n7⟩, r15, di, dx, r14⟩ := pre
  have sk := ok.stk
  have rd := ok.rd
  have rb := ok.rb
  have dh := ok.dEnd
  have bh := ok.bEnd
  have small : t.k ≤ 8 := by cases t <;> decide
  have spN : (x.regValue .rsp).toNat = E.R - 48 := sp ▸ E.sp_toNat 48
  have tk : Take.TOk x (E.R-48) E.d E.b E.raw (E.pos+1) t.k :=
    ⟨di ▸ E.sp_toNat 48, by rw [com.rsi, toNat_ofNat_lt (by omega)], dx, small,
      ok.decAt m on com.mem pos (by omega), by omega, by omega, by omega, by omega, by omega,
      by omega, dh, bh, .inl (by omega), .inr (by omega), ok.db⟩
  obtain ⟨frame, result⟩ := rel _ _ _ _ _ _ tk
  have fr (a : Nat) (stack : ¬ (E.R-56 ≤ a ∧ a < E.R-32))
      (dec : ¬ (E.d+16 ≤ a ∧ a < E.d+24)) : Control.gateByte y a = Control.gateByte x a := by
    apply frame a (by omega) dec
    rw [spN]; omega
  have kept : Mem E y := by
    intro z outside
    unfold InW at outside
    exact (fr _ (by omega) (by omega)).trans (com.mem _ outside)
  have slotsY : Slots E y := by
    obtain ⟨a, b, c⟩ := «slots»
    exact ⟨AttestWord.same (fun j hj => fr _ (by omega) (by omega)) a,
      AttestWord.same (fun j hj => fr _ (by omega) (by omega)) b,
      AttestWord.same (fun j hj => fr _ (by omega) (by omega)) c⟩
  have after : After E t y :=
    ⟨⟨(saved .rsp (by decide)).trans sp, slotsY⟩, (saved .r15 (by decide)).trans r15,
      (saved .r14 (by decide)).trans r14, (saved .rbx (by decide)).trans major, hp, ai, n6, n7⟩
  refine ⟨by rw [rip, pc]; cases t <;> rfl, ⟨si.trans com.rsi,
    (saved .rbp (by decide)).trans com.rbp, (saved .r12 (by decide)).trans com.r12,
    (saved .r13 (by decide)).trans com.r13, kept⟩, after, ?_⟩
  rcases result with ⟨room, ptr, len, dec⟩ | err
  · have slot : E.R - 48 + 8 = E.R - 40 := by omega
    rw [slot] at len
    exact .inr ⟨by simpa only [← Nat.add_assoc] using (attest_of_word (by omega) ptr),
      attest_of_word (by omega) len, attest_of_word (by omega) dec.2.2.1, room⟩
  · exact .inl (attest_of_word (by decide) err)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
