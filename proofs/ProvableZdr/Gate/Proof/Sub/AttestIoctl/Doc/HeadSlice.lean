import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadCalls
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWrite

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include ok inv sel step

theorem s_a0 (t : TS) (src : (HPos.a0 t).holds E x) : Next E (.a1 t) x y i es := by
  obtain ⟨pc, com, after, result⟩ := src
  have sp := after.1.1
  have := ok.stk
  have := ok.top
  cases t
  case' k2 => head_row F405e70.step405fad Sub.Kept.RegRows.R405e70.reg405fad F405e70.row405fad
  case' k4 => head_row F405e70.step405f3a Sub.Kept.RegRows.R405e70.reg405f3a F405e70.row405f3a
  case' k8 => head_row F405e70.step405f74 Sub.Kept.RegRows.R405e70.reg405f74 F405e70.row405f74
  all_goals
    have ld : y.regValue .rax = memLoad x.external (x.regValue .rsp + BitVec.ofNat 64 0) 64 := eff.writes
    have addr : (x.regValue .rsp + BitVec.ofNat 64 0).toNat = E.R-48 := by
      rw [sp]; exact addr_eq rfl 0 (by have := E.R_lt; omega)
    refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), After.of ks (by decide) ms after, ?_⟩
    rcases result with err | ⟨ptr, len, pos, room⟩
    · exact .inl (ld.trans (load_at inv.endpoint.refined.machine sel addr (by omega) (by omega) err))
    · exact .inr ⟨AttestWord.of_same ms len, PosAt.same ms pos, room,
        ld.trans (load_at inv.endpoint.refined.machine sel addr (by omega) (by omega) ptr)⟩

theorem s_a1 (t : TS) (src : (HPos.a1 t).holds E x) : Next E (.a2 t) x y i es := by
  obtain ⟨pc, com, after, result⟩ := src
  have := ok.stk
  have := ok.rb
  have := ok.bEnd
  cases t
  case' k2 => head_row F405e70.step405fb1 Sub.Kept.RegRows.R405e70.reg405fb1 F405e70.row405fb1
  case' k4 => head_row F405e70.step405f3e Sub.Kept.RegRows.R405e70.reg405f3e F405e70.row405f3e
  case' k8 => head_row F405e70.step405f78 Sub.Kept.RegRows.R405e70.reg405f78 F405e70.row405f78
  all_goals
    have zf : (fl y).ZF = ((x.regValue .rax &&& x.regValue .rax) == (0 : BitVec 64)) := eff.flags.2.2.2.1
    simp only [BitVec.and_self] at zf
    refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), After.of ks (by decide) ms after, ?_⟩
    rcases result with zero | ⟨len, pos, room, ptr⟩
    · exact .inl (by simpa only [zero, beq_self_eq_true] using zf)
    · have ne : BitVec.ofNat 64 (E.b+E.pos+1) ≠ 0 := by
        intro eq
        have nonwrap : E.b+E.pos+1 < 2^64 := by omega
        have n := congrArg BitVec.toNat eq
        rw [toNat_ofNat_lt nonwrap] at n
        change E.b+E.pos+1 = 0 at n; omega
      refine .inr ⟨AttestWord.of_same ms len, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr, ?_⟩
      rw [ptr, beq_eq_false_iff_ne.mpr ne] at zf
      exact zf

theorem s_a3 (t : TS) (src : (HPos.a3 t).holds E x) : Next E (.a4 t) x y i es := by
  obtain ⟨pc, com, after, width, pos, room, ptr⟩ := src
  have addr : (x.regValue .rsp + BitVec.ofNat 64 8).toNat = E.R-40 := by
    rw [after.1.1]
    have := E.R_lt
    have := ok.stk
    exact (addr_eq rfl 8 (by omega)).trans (by omega)
  have := ok.stk
  have := ok.top
  have ld := load_at inv.endpoint.refined.machine sel addr (by omega) (by omega) width
  cases t
  case' k2 => head_row F405e70.step405fb6 Sub.Kept.RegRows.R405e70.reg405fb6 F405e70.row405fb6
  case' k4 => head_row F405e70.step405f47 Sub.Kept.RegRows.R405e70.reg405f47 F405e70.row405f47
  case' k8 => head_row F405e70.step405f7d Sub.Kept.RegRows.R405e70.reg405f7d F405e70.row405f7d
  all_goals
    have zf := eff.flags.2.2.2.1
    refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), After.of ks (by decide) ms after, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr, ?_⟩
    first
      | change (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsp + BitVec.ofNat 64 8) 64) 2).ZF at zf
      | change (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsp + BitVec.ofNat 64 8) 64) 4).ZF at zf
      | change (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsp + BitVec.ofNat 64 8) 64) 8).ZF at zf
    rw [ld] at zf
    exact zf.trans (by decide)

omit ok in
theorem s_a5 (t : TS) (src : (HPos.a5 t).holds E x) :
    Next E (match t with | .k2 => .fc1 | .k4 => .f56 | .k8 => .f88) x y i es := by
  obtain ⟨pc, com, after, pos, room, ptr⟩ := src
  cases t
  case' k2 => head_row F405e70.step405fbe Sub.Kept.RegRows.R405e70.reg405fbe F405e70.row405fbe
  case' k4 => head_row F405e70.step405f53 Sub.Kept.RegRows.R405e70.reg405f53 F405e70.row405f53
  case' k8 => head_row F405e70.step405f85 Sub.Kept.RegRows.R405e70.reg405f85 F405e70.row405f85
  all_goals
    have wr : y.regValue .rdi = x.regValue .r15 := eff.writes
    exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
      ⟨After.of ks (by decide) ms after, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩, wr.trans after.2.1⟩

omit ok in
theorem s_fef (src : HPos.fef.holds E x) : Next E .ff4 x y i es := by
  obtain ⟨pc, com, body, ptr⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fef inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fef inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405fef inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), Body.of (ks _ (by decide)) ms body, (ks _ (by decide)).trans ptr⟩

omit ok in
theorem s_ff4 (src : HPos.ff4.holds E x) : Next E .ff7 x y i es := by
  obtain ⟨pc, com, body, ptr⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ff4 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ff4 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ff4 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rdi = x.regValue .r15 := eff.writes
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), Body.of (ks _ (by decide)) ms body,
    (ks _ (by decide)).trans ptr, wr.trans ptr⟩

theorem s_ff7 (src : HPos.ff7.holds E x) : Next E .ffb x y i es := by
  obtain ⟨pc, com, body, ptr, di⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ff7 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ff7 inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405ff7 inv sel pc step).1
  have out : OutWrite E x y 1 1 := outWrite_of_reg ok (r := 15) (by decide) ptr write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  exact ⟨keep, on, rip, comY, bodyY, (ks _ (by decide)).trans di⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
