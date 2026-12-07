import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostCases
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCore
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R406310

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables attest_jcc8_step condHolds_2 condHolds_5 condHolds_7)

private theorem FrameB.same {E : Env} {x y : KernelState}
    (f : FrameB E x) (same : ∀ a, Control.gateByte y a = Control.gateByte x a) : FrameB E y :=
  fun z h1 h2 h3 => (same z).trans (f z h1 h2 h3)

theorem s358 : Advance .p358 .p35c := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406358 m on pc step rfl
  have wsp : y.regValue .rsp = x.regValue .rsp + 0x18 := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, by rw [wsp, bc.1]; rfl,
    ⟨AttestWord.same same bc.2.2.2.1.1, AttestWord.same same bc.2.2.2.1.2⟩,
    bc.2.2.2.2.same same, AttestWord.same same result⟩

theorem s35c : Advance .p35c .p35d := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, sp, «slots», frame, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40635c m on pc step rfl
  have writes : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 ∧
      y.regValue .rsp = x.regValue .rsp + 8 := eff.writes
  rw [sp] at writes
  exact ⟨tbl, eff.rip, kept% eff kp, writes.2, writes.1.trans
    (load64 m on (A := 0x4479b8) rfl «slots».2 (by decide) (by decide)),
    AttestWord.same same «slots».1, frame.same same, AttestWord.same same result⟩

theorem s35d : Advance .p35d .p35f := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, sp, bx, r14, frame, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40635d m on pc step rfl
  have writes : y.regValue .r14 = memLoad x.external (x.regValue .rsp) 64 ∧
      y.regValue .rsp = x.regValue .rsp + 8 := eff.writes
  rw [sp] at writes
  exact ⟨tbl, eff.rip, kept% eff kp, writes.2,
    (show y.regValue .rbx = x.regValue .rbx from reg% eff 3).trans bx, writes.1.trans
    (load64 m on (A := 0x4479c0) rfl r14 (by decide) (by decide)), frame.same same, AttestWord.same same result⟩

theorem s394 : Advance .p394 .p398 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406394 m on pc step rfl
  have wsp : y.regValue .rsp = x.regValue .rsp + 0x18 := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, by rw [wsp, bc.1]; rfl,
    ⟨AttestWord.same same bc.2.2.2.1.1, AttestWord.same same bc.2.2.2.1.2⟩,
    bc.2.2.2.2.same same, result.same same⟩

theorem s398 : Advance .p398 .p399 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, sp, «slots», frame, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406398 m on pc step rfl
  have writes : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 ∧
      y.regValue .rsp = x.regValue .rsp + 8 := eff.writes
  rw [sp] at writes
  exact ⟨tbl, eff.rip, kept% eff kp, writes.2, writes.1.trans
    (load64 m on (A := 0x4479b8) rfl «slots».2 (by decide) (by decide)),
    AttestWord.same same «slots».1, frame.same same, result.same same⟩

theorem s399 : Advance .p399 .p39b := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, sp, bx, r14, frame, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406399 m on pc step rfl
  have writes : y.regValue .r14 = memLoad x.external (x.regValue .rsp) 64 ∧
      y.regValue .rsp = x.regValue .rsp + 8 := eff.writes
  rw [sp] at writes
  exact ⟨tbl, eff.rip, kept% eff kp, writes.2,
    (show y.regValue .rbx = x.regValue .rbx from reg% eff 3).trans bx, writes.1.trans
    (load64 m on (A := 0x4479c0) rfl r14 (by decide) (by decide)), frame.same same, result.same same⟩

private theorem saved_at_return {E : Env} {x y : KernelState}
    (regs : ∀ r : Syntax.Reg, r ≠ .rsp → y.regValue r = x.regValue r)
    (kp : Kp E.a x) (bx : x.regValue .rbx = E.a.regValue .rbx)
    (r14 : x.regValue .r14 = E.a.regValue .r14) (sp : y.regValue .rsp = E.a.regValue .rsp) :
    CalleeSaved E.a y := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (regs _ (by decide)).trans bx
  · exact (regs _ (by decide)).trans kp.1
  · exact (regs _ (by decide)).trans kp.2.1
  · exact (regs _ (by decide)).trans kp.2.2.1
  · exact (regs _ (by decide)).trans r14
  · exact (regs _ (by decide)).trans kp.2.2.2
  · exact sp

private theorem frame_at_return {E : Env} {x y : KernelState} (ok : E.Ok) (fr : FrameB E x)
    (ext : y.external = x.external) : MapMaxDraft.FrameK E.a y E.o 16 E.d 0x1000 := by
  intro a out dec stack
  rw [ok.rsp] at stack
  exact (gateByte_of_ext ext a).trans (fr a out dec stack)

theorem s35f : ReturnStep .p35f := by
  intro E h w x y i es ok inv on src step ext sp
  obtain ⟨pc, kp, _, bx, r14, frame, result⟩ := src
  have regs : ∀ r : Syntax.Reg, r ≠ .rsp → y.regValue r = x.regValue r := fun r hr =>
    Sub.Kept.RegRows.R406310.reg40635f inv on (by rw [pc]; rfl) step r (by simpa using hr)
  refine ⟨saved_at_return regs kp bx r14 sp, frame_at_return ok frame ext, ?_⟩
  exact .inr (MapMaxDraft.mapMax_bytesAt_of_ext ext
    (word_of_attest inv.endpoint.refined.machine on (n := 0) (by decide) result))

theorem s39b : ReturnStep .p39b := by
  intro E h w x y i es ok inv on src step ext sp
  obtain ⟨pc, kp, _, bx, r14, frame, result⟩ := src
  have regs : ∀ r : Syntax.Reg, r ≠ .rsp → y.regValue r = x.regValue r := fun r hr =>
    Sub.Kept.RegRows.R406310.reg40639b inv on (by rw [pc]; rfl) step r (by simpa using hr)
  refine ⟨saved_at_return regs kp bx r14 sp, frame_at_return ok frame ext, ?_⟩
  obtain ⟨v,p,⟨hd,cap,fits,dc⟩,ptr,len⟩ := result
  obtain ⟨w0,w8,w16,tag,raw⟩ := dc
  have m := inv.endpoint.refined.machine
  have size := ok.bHi
  have read {a n : Nat} (small : n < 2 ^ 64) (word : AttestWord x a (BitVec.ofNat 64 n)) :
      wordAt y a n := MapMaxDraft.mapMax_bytesAt_of_ext ext (word_of_attest m on small word)
  refine .inl ⟨v, p, hd, cap, fits, read (by omega) ptr, read (by omega) len,
    read (by omega) w0, read (by omega) w8, read (by omega) w16, (gateByte_of_ext ext _).trans tag, ?_⟩
  exact MapMaxDraft.mapMax_bytesAt_of_ext ext (Receive.bytesAt_of_gateBytes m on fun j => raw j.val j.isLt)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
