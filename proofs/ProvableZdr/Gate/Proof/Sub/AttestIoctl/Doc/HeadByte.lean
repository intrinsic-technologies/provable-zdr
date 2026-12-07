import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValues
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWrite

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

/-- Address of a byte indexed from the decoder's slice. -/
theorem byteAddress {x y : BitVec 64} {b p k : Nat} (base : x = BitVec.ofNat 64 b)
    (idx : y = BitVec.ofNat 64 p) (lt : b + p + k < 2^64) :
    (x + (y <<< 0) + BitVec.ofNat 64 k).toNat = b + p + k := by
  rw [base, idx]
  simp only [BitVec.shiftLeft_zero, ofNat_add_ofNat, toNat_ofNat_lt lt]

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include ok inv sel step

theorem s_e8a (src : HPos.e8a.holds E x) : Next E .e8d x y i es := by
  obtain ⟨pc, com, body, entry, ax, cx, hp⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e8a inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e8a inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e8a inv.endpoint.refined.machine sel pc step rfl
  have := ok.stk
  have := ok.rd
  have := ok.dEnd
  have addr := addr_eq com.rsi 0 (by omega)
  have wr : y.regValue .rdx = memLoad x.external (x.regValue .rsi + BitVec.ofNat 64 0) 64 := eff.writes
  rw [load_at inv.endpoint.refined.machine sel addr (by omega) (by omega) (ok.buf_word com.mem)] at wr
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, hp, wr⟩ <;> fin

theorem s_e8d (src : HPos.e8d.holds E x) : Next E .e92 x y i es := by
  obtain ⟨pc, com, body, entry, ax, cx, hp, dx⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e8d inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e8d inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e8d inv.endpoint.refined.machine sel pc step rfl
  have := ok.stk
  have := ok.rb
  have := ok.bEnd
  let a := x.regValue .rdx + (x.regValue .rcx <<< 0) + BitVec.ofNat 64 0
  have address : a.toNat = E.b + E.pos := byteAddress dx cx (k := 0) (by omega)
  have loaded := load8 inv.endpoint.refined.machine sel (a := a)
    (by rw [address]; omega) (by rw [address]; omega) (address ▸ ok.byte com.mem hp)
  have wr : y.regValue .r8 = ((memLoad x.external a 8).setWidth 32).setWidth 64 := eff.writes
  have val : y.regValue .r8 = BitVec.ofNat 64 E.hd := by
    rw [wr, loaded]
    exact (by decide +kernel : ∀ h : Fin 256,
      ((BitVec.ofNat 8 (UInt8.ofNat h.val).toNat).setWidth 32).setWidth 64 =
        BitVec.ofNat 64 h.val) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, hp, ?_, val⟩ <;> fin

omit ok in
theorem s_e92 (src : HPos.e92.holds E x) : Next E .e96 x y i es := by
  obtain ⟨pc, com, body, entry, ax, cx, hp, dx, r8⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e92 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e92 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e92 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .r9 = x.regValue .rcx + BitVec.ofNat 64 1 := eff.writes
  rw [cx, ofNat_add_ofNat] at wr
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, hp, ?_, ?_, wr⟩ <;> fin

include my in
theorem s_e96 (src : HPos.e96.holds E x) : Next E .e9a x y i es := by
  obtain ⟨pc, com, body, ⟨di, _⟩, ax, cx, hp, dx, r8, r9⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e96 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e96 inv sel (by rw [pc]; rfl) step
  have ws := (W405e70.write405e96 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405e96 inv.endpoint.refined.machine sel pc step
  have on := selected_of_row row sel
  have := ok.rd
  have := ok.stk
  have := ok.dEnd
  have addr := addr_eq com.rsi 16 (by omega)
  have out : ∀ z, ¬ (E.d+16 ≤ z ∧ z < E.d+16+8) → Control.gateByte y z = Control.gateByte x z :=
    fun z hz => ws z (not_window addr (by omega) hz)
  have st : memLoad y.external (x.regValue .rsi + BitVec.ofNat 64 16) 64 = x.regValue .r9 := eff.writes
  have p := stored_word my on st (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, r9] at p
  have fy : Mem E y := Mem.store out (fun z lo hi => .inr (.inl ⟨lo, hi⟩)) com.mem
  obtain ⟨sp, a, b, c⟩ := body
  exact ⟨keep, on, rip, Com.of ks (by decide) com fy,
    ⟨⟨(ks _ (by decide)).trans sp, AttestWord.same (fun j hj => out _ (by omega)) a,
      AttestWord.same (fun j hj => out _ (by omega)) b, AttestWord.same (fun j hj => out _ (by omega)) c⟩,
      (ks _ (by decide)).trans di⟩,
    ⟨hp, p, (ks _ (by decide)).trans ax, (ks _ (by decide)).trans cx,
      (ks _ (by decide)).trans dx, (ks _ (by decide)).trans r9⟩, (ks _ (by decide)).trans r8⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
