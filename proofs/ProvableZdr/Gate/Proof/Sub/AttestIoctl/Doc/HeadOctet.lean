import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadByte

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include ok inv sel step

theorem s_efa (src : HPos.efa.holds E x) : Next E .efd x y i es := by
  obtain ⟨pc, com, er, scan, bx, n7, n6, ai⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405efa inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405efa inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405efa inv.endpoint.refined.machine sel pc step rfl
  have cf : (fl y).CF = (cmpSpec (x.regValue .r9) (x.regValue .rax)).CF := eff.flags.1
  have hp := scan.1
  have := ok.bEnd
  rw [cmp_cf_eq, scan.2.2.2.2.2, scan.2.2.1, toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega)] at cf
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, n7, n6, ai, cf⟩ <;> fin

theorem s_eff (src : HPos.eff.holds E x) : Next E .f04 x y i es := by
  obtain ⟨pc, com, er, scan, bx, n7, n6, ai, room⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405eff inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405eff inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405eff inv.endpoint.refined.machine sel pc step rfl
  have := ok.rb
  have := ok.stk
  have := ok.bEnd
  let a := x.regValue .rdx + (x.regValue .rcx <<< 0) + BitVec.ofNat 64 1
  have addr : a.toNat = E.b + E.pos + 1 :=
    byteAddress scan.2.2.2.2.1 scan.2.2.2.1 (k := 1) (by omega)
  have byte := ok.byte com.mem room
  rw [← Nat.add_assoc] at byte
  have ld := load8 inv.endpoint.refined.machine sel (a := a) (by rw [addr]; omega)
    (by rw [addr]; omega) (addr ▸ byte)
  have wr : y.regValue .rax = ((memLoad x.external a 8).setWidth 32).setWidth 64 := eff.writes
  rw [ld] at wr
  have ax := wr.trans ((by decide +kernel : ∀ h : Fin 256,
    ((BitVec.ofNat 8 (UInt8.ofNat h.val).toNat).setWidth 32).setWidth 64 = BitVec.ofNat 64 h.val)
      ⟨_, E.at_lt (E.pos+1)⟩)
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, PosAt.same ms scan.2.1,
    (ks _ (by decide)).trans scan.2.2.2.1, (ks _ (by decide)).trans bx, n7, n6, ai, room, ax⟩ <;> fin

omit ok in
theorem s_f04 (src : HPos.f04.holds E x) : Next E .f08 x y i es := by
  obtain ⟨pc, com, er, pos, cx, bx, n7, n6, ai, room, ax⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f04 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f04 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f04 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rcx = x.regValue .rcx + BitVec.ofNat 64 2 := eff.writes
  rw [cx, ofNat_add_ofNat] at wr
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, PosAt.same ms pos, ?_, n7, n6, ai,
    room, ?_, wr⟩ <;> fin

include my in
theorem s_f08 (src : HPos.f08.holds E x) : Next E .f0c x y i es := by
  obtain ⟨pc, com, ⟨⟨sp, a, b, c⟩, di⟩, _, bx, n7, n6, ai, room, ax, cx⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f08 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f08 inv sel (by rw [pc]; rfl) step
  have ws := (W405e70.write405f08 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405f08 inv.endpoint.refined.machine sel pc step
  have on := selected_of_row row sel
  have := ok.rd
  have := ok.stk
  have := ok.dEnd
  have addr := addr_eq com.rsi 16 (by omega)
  have out : ∀ z, ¬ (E.d+16 ≤ z ∧ z < E.d+16+8) → Control.gateByte y z = Control.gateByte x z :=
    fun z hz => ws z (not_window addr (by omega) hz)
  have st : memLoad y.external (x.regValue .rsi + BitVec.ofNat 64 16) 64 = x.regValue .rcx := eff.writes
  have p := stored_word my on st (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, cx] at p
  have fy : Mem E y := Mem.store out (fun z lo hi => .inr (.inl ⟨lo, hi⟩)) com.mem
  exact ⟨keep, on, rip, Com.of ks (by decide) com fy,
    ⟨⟨(ks _ (by decide)).trans sp, AttestWord.same (fun j hj => out _ (by omega)) a,
      AttestWord.same (fun j hj => out _ (by omega)) b, AttestWord.same (fun j hj => out _ (by omega)) c⟩,
      (ks _ (by decide)).trans di⟩, p, (ks _ (by decide)).trans bx,
    n7, n6, ai, room, (ks _ (by decide)).trans ax⟩

omit ok in
theorem s_f0c (src : HPos.f0c.holds E x) : Next E .f10 x y i es := by
  obtain ⟨pc, com, er, pos, bx, n7, n6, ai, room, ax⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f0c inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f0c inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f0c inv.endpoint.refined.machine sel pc step rfl
  have cf : (fl y).CF = (cmpSpec (x.regValue .rax) 23).CF := eff.flags.1
  have zf : (fl y).ZF = (cmpSpec (x.regValue .rax) 23).ZF := eff.flags.2.2.2.1
  have flags : condHolds 7 (fl y) = decide (23 < E.at (E.pos+1)) := by
    rw [AttestEnc.condHolds_7, cf, zf, cmp_cf_eq, cmp_zf_eq, ax]
    exact (by decide +kernel : ∀ h : Fin 256,
      (!(decide ((BitVec.ofNat 64 h.val).toNat < (23 : BitVec 64).toNat) ||
        decide ((BitVec.ofNat 64 h.val).toNat = (23 : BitVec 64).toNat))) = decide (23 < h.val))
      ⟨_, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, PosAt.same ms pos, ?_, n7, n6, ai,
    room, ?_, flags⟩ <;> fin

theorem s_f12 (src : HPos.f12.holds E x) : Next E .f16 x y i es := by
  obtain ⟨pc, com, er, pos, bx, n7, n6, ai, room, ax⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f12 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f12 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f12 inv.endpoint.refined.machine sel pc step rfl
  have := ok.stk
  have := ok.rd
  have := ok.dEnd
  have addr := addr_eq com.rsi 24 (by omega)
  have ld := load8 inv.endpoint.refined.machine sel (by rw [addr]; omega) (by rw [addr]; omega)
    (addr ▸ ok.strict com.mem)
  have zf : (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsi + BitVec.ofNat 64 24) 8) 0).ZF :=
    eff.flags.2.2.2.1
  rw [ld] at zf
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, PosAt.same ms pos, ?_, n7, n6, ai,
    room, ?_, zf.trans (by decide)⟩ <;> fin

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
