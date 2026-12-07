import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostCases

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables attest_jcc8_step condHolds_2 condHolds_5 condHolds_7)

private theorem outAddr {E : Env} {x : KernelState} (ok : E.Ok) (bc : BaseC E x) {k : Nat}
    (hk : k ≤ 16) : (x.regValue .rbx + BitVec.ofNat 64 k).toNat = E.o + k :=
  toNat_lit_add bc.2.1 (by have := ok.oHi; omega)

private theorem decApart {E : Env} (ok : E.Ok) {a k : Nat} (l : E.o ≤ a) (r : a + k ≤ E.o + 16) :
    (E.d + 0x20 ≤ a ∨ a + k ≤ E.d) ∧ (E.b + E.raw.size ≤ a ∨ a + k ≤ E.b) := by
  have := ok.od
  have := ok.bo
  omega

theorem s348 : Advance .p348 .p34c := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row406348 inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 8).toNat = E.o + 8 := outAddr ok bc (by decide)
  have outside := kept_store (n := 8) (A := x.regValue .rbx + 8) (v := 0x4)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o + 8) 1 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  exact ⟨tbl, eff.rip, kept% eff kp, base⟩

theorem s34e : Advance .p34e .p351 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row40634e inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 8).toNat = E.o + 8 := outAddr ok bc (by decide)
  have outside := kept_store (n := 8) (A := x.regValue .rbx + 8) (v := (x.regValue .rax).setWidth 8)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o + 8) 1 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  exact ⟨tbl, eff.rip, kept% eff kp, base⟩

theorem s373 : Advance .p373 .p377 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row406373 inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 8).toNat = E.o + 8 := outAddr ok bc (by decide)
  have outside := kept_store (n := 8) (A := x.regValue .rbx + 8) (v := 0x1)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o + 8) 1 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  exact ⟨tbl, eff.rip, kept% eff kp, base⟩

theorem s351 : Advance .p351 .p358 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row406351 inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 0).toNat = E.o := outAddr ok bc (k := 0) (by decide)
  have outside := kept_store (n := 64) (A := x.regValue .rbx + 0) (v := 0)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o) 8 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  have write : memLoad y.external (x.regValue .rbx + 0) 64 = 0 := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, base, stored64 my (selected_of_tables tbl on) addr write
    (by have := ok.oLo; omega) (by have := ok.oHi; omega)⟩

theorem s389 : Advance .p389 .p38d := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, di, fits, si⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row406389 inv.endpoint.refined.machine on pc step
  have bc := md.1
  have addr : (x.regValue .r14 + 16).toNat = E.d + 16 := toNat_lit_add (k := 16) bc.2.2.1 (by have := ok.dHi; omega)
  have outside := kept_store (n := 64) (A := x.regValue .r14 + 16) (v := x.regValue .rsi)
    addr (by have := ok.dHi; omega) keep
  have allowed : Writable E (E.d + 16) 8 := .inr (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  have write : memLoad y.external (x.regValue .r14 + 16) 64 = x.regValue .rsi := eff.writes
  have pos := stored64 my (selected_of_tables tbl on) addr (write.trans si)
    (by have := ok.dLo; omega) (by have := ok.dHi; omega)
  obtain ⟨w0, w8, _, tag, bs⟩ := md.2.1.1
  have bytes : Bs y E.b E.raw := by
    intro j hj
    exact (outside _ (by have := ok.bd; omega)).trans (bs j hj)
  refine ⟨tbl, eff.rip, kept% eff kp, base, v, p, ⟨md.2.1.2, md.2.2.2, fits, ?_⟩,
    (show y.regValue .rax = x.regValue .rax from reg% eff 0).trans md.2.2.1,
    (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di⟩
  exact ⟨AttestWord.out outside (by omega) w0, AttestWord.out outside (by omega) w8,
    pos, (outside _ (by omega)).trans tag, bytes⟩

theorem s38d : Advance .p38d .p390 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, v, p, ⟨hd, cap, fits, dc⟩, ax, di⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row40638d inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 0).toNat = E.o := outAddr ok bc (k := 0) (by decide)
  have outside := kept_store (n := 64) (A := x.regValue .rbx + 0) (v := x.regValue .rdi)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o) 8 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  have write : memLoad y.external (x.regValue .rbx + 0) 64 = x.regValue .rdi := eff.writes
  have word := stored64 my (selected_of_tables tbl on) addr (write.trans di)
    (by have := ok.oLo; omega) (by have := ok.oHi; omega)
  have apart := decApart ok (a := E.o) (k := 8) (by omega) (by omega)
  exact ⟨tbl, eff.rip, kept% eff kp, base, v, p, ⟨hd, cap, fits, dc.out outside apart.1 apart.2⟩,
    (show y.regValue .rax = x.regValue .rax from reg% eff 0).trans ax, word⟩

theorem s390 : Advance .p390 .p394 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, v, p, ⟨hd, cap, fits, dc⟩, ax, word⟩ := src
  obtain ⟨tbl, eff, keep, _⟩ := row_step_mem F406310.row406390 inv.endpoint.refined.machine on pc step
  have addr : (x.regValue .rbx + 8).toNat = E.o + 8 := outAddr ok bc (by decide)
  have outside := kept_store (n := 64) (A := x.regValue .rbx + 8) (v := x.regValue .rax)
    addr (by have := ok.oHi; omega) keep
  have allowed : Writable E (E.o + 8) 8 := .inl (by constructor <;> omega)
  have base := bc.of ok (reg% eff 4) (reg% eff 3) (reg% eff 14) allowed outside
  have write : memLoad y.external (x.regValue .rbx + 8) 64 = x.regValue .rax := eff.writes
  have len := stored64 my (selected_of_tables tbl on) addr (write.trans ax)
    (by have := ok.oLo; omega) (by have := ok.oHi; omega)
  have apart := decApart ok (a := E.o + 8) (k := 8) (by omega) (by omega)
  exact ⟨tbl, eff.rip, kept% eff kp, base, v, p, ⟨hd, cap, fits, dc.out outside apart.1 apart.2⟩,
    AttestWord.out outside (by omega) word, len⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
