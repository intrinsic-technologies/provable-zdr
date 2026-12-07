import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArm
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # Static facts behind `OpenSiteNotCleanup` (C1)

PID 1 has four `open` wrappers, each with constant arguments:
* `0x400370` (`SYSCALL 0x400386`), called only from `0x400990` (boot);
* `0x400390` (`SYSCALL 0x4003a6`), called only from `0x400a88` (boot);
* `0x4003b0` (`SYSCALL 0x4003c6`, model create), called only from `0x400fdc` (LOAD arm);
* `0x4003d0` (`SYSCALL 0x4003e6`, model truncate, `0x4070ef`/`0x80201`/`0`), from `gate_cleanup`.

None of the first three runs at the cleanup site:
* `bootPCs`, the entry stub and the part of `gate_main` before its first site marker whose
  predecessors all lie in it, is reached only at the `.boot` site;
* `larmPCs`, the LOAD arm `0x400fbf .. 0x400fe5` after the marker `0x400fb8`, only at `.load`;
  its CALL `0x400fce` enters `record_phase` with `edx = 4`, which `gate_phase` dispatches to row 3
  (`0x401dc5`), whose closure (five address ranges, `inH4`) holds no site marker.

This is the method of `ReqArm` (O1); generic lemmas are reused from there. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov

namespace Sub.Pid1OpenSites.Launch.OpenSite

open Sub.Kept
open Sub.Pid1Stack (callPC)

/-! ## Regions -/

/-- The entry stub up to its CALL of `gate_main`. -/
def entryPCs : List Nat := [0x400000, 0x400003, 0x40000a]

/-- `gate_main` before its first site marker, closed under predecessors. -/
def bootMain : List Nat := [
  0x400980, 0x400981, 0x400983, 0x400985, 0x400987, 0x400989, 0x40098a, 0x40098e, 0x400990,
  0x400995, 0x400999, 0x40099b, 0x40099e, 0x4009a4, 0x4009b5, 0x4009be, 0x4009c7, 0x4009cc,
  0x4009d1, 0x4009e0, 0x4009e3, 0x4009e6, 0x4009e9, 0x4009ee, 0x4009f2, 0x4009f4, 0x4009f7,
  0x4009f9, 0x4009fc, 0x4009fe, 0x400a01, 0x400a04, 0x400a06, 0x400a10, 0x400a15, 0x400a1f,
  0x400a24, 0x400a27, 0x400a2d, 0x400a32, 0x400a37, 0x400a40, 0x400a45, 0x400a48, 0x400a4b,
  0x400a50, 0x400a54, 0x400a56, 0x400a5a, 0x400a60, 0x400a63, 0x400a69, 0x400a6c, 0x400a71,
  0x400a74, 0x400a7a, 0x400a7f, 0x400a82, 0x400a88, 0x400a8d, 0x400a91, 0x400a93, 0x400a99,
  0x400a9f, 0x400aa2, 0x400aa7, 0x400aac, 0x400aae, 0x400ab4, 0x400ab7, 0x400abc, 0x400abe,
  0x400ac4, 0x400ac9, 0x400ace, 0x400ad2, 0x400ad8, 0x400adb, 0x400ae2, 0x400ae9, 0x400af4,
  0x400aff, 0x400b0a, 0x400b15, 0x400b20, 0x400b2a, 0x400b35, 0x400b40, 0x400b4b, 0x400b56]

def bootPCs : List Nat := entryPCs ++ bootMain

/-- The LOAD arm after its marker `0x400fb8`. -/
def larmPCs : List Nat :=
  [0x400fbf, 0x400fc6, 0x400fcb, 0x400fce, 0x400fd3, 0x400fd6, 0x400fdc, 0x400fe1, 0x400fe5]

/-- The closure of `gate_phase`'s row 3 (`0x401dc5`), as inclusive address ranges. -/
def h4Ranges : List (Nat × Nat) := [
  (0x401dc5, 0x402bda), (0x40341a, 0x4036a3), (0x403afd, 0x40443f), (0x4046bb, 0x40570e),
  (0x4057dd, 0x405ce5)]

def inH4 (p : Nat) : Bool := h4Ranges.any fun r => decide (r.1 ≤ p) && decide (p ≤ r.2)

def regionPCs : List Nat := bootPCs ++ larmPCs ++ ReqArm.recPCs ++ ReqArm.proPCs

/-! ## Census checks -/

set_option maxRecDepth 16384 in
theorem markers_apart : regionPCs.all (· ∉ ReqArm.markerPCs) = true ∧
    ReqArm.markerPCs.all (fun p => !inH4 p) = true := by
  decide +kernel

/-- `bootPCs` is entered only from itself (calls: their continuations only from `bootMain`). -/
def bootEntryOk : Nat × Flow → Bool
  | (p, .next ts) => ts.all fun q => !bootPCs.contains q || bootPCs.contains p
  | (p, .call t c) => (!bootPCs.contains t || bootPCs.contains p) &&
      (!bootPCs.contains c || bootMain.contains p)
  | (p, .syscall c) => !bootPCs.contains c && !bootPCs.contains p
  | _ => true

set_option maxRecDepth 16384 in
theorem boot_entry : successors.all bootEntryOk = true := by decide +kernel

set_option maxRecDepth 16384 in
/-- No CALL in `bootMain` enters `record_phase`. -/
theorem boot_no_rec : bootMain.all (fun p => Sub.Kept.callTarget p != some 0x400014) = true := by
  decide +kernel

theorem boot_main_pcs : bootMain.all (fun p => p != 0x40000a && p != 0x400020 && p != 0x403af3) = true := by
  decide

/-- The LOAD arm is entered at `0x400fbf` from its marker, at `0x400fd3`/`0x400fe1` only by the
RETs of its CALLs, and otherwise only from itself. -/
def larmEntryOk : Nat × Flow → Bool
  | (p, .next ts) =>
      ts.all (fun q => !larmPCs.contains q || p == 0x400fb8 || larmPCs.contains p) &&
      (!ts.contains 0x400fbf || p == 0x400fb8) && (!ts.contains 0x400fc6 || p == 0x400fbf) &&
      (!ts.contains 0x400fcb || p == 0x400fc6) && (!ts.contains 0x400fce || p == 0x400fcb) &&
      !ts.contains 0x400fd3 && !ts.contains 0x400fe1
  | (p, .call t c) => !larmPCs.contains t &&
      (!larmPCs.contains c || (c == 0x400fd3 && p == 0x400fce) || (c == 0x400fe1 && p == 0x400fdc))
  | (_, .syscall c) => !larmPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem larm_entry : successors.all larmEntryOk = true := by decide +kernel

/-- The closure of row 3 stays in its ranges; its CALLs continue there; it issues no SYSCALL. -/
def h4StepOk : Nat × Flow → Bool
  | (p, .next ts) => !inH4 p || ts.all inH4
  | (p, .call _ c) => !inH4 p || inH4 c
  | (p, .syscall _) => !inH4 p
  | _ => true

set_option maxRecDepth 16384 in
theorem h4_step : successors.all h4StepOk = true := by decide +kernel

def sysRowOk : Nat × Flow → Bool
  | (p, .syscall c) => !regionPCs.contains p && !regionPCs.contains c && !inH4 p && !inH4 c &&
      p != 0x400083 && c != 0x400083
  | _ => true

set_option maxRecDepth 16384 in
theorem sys_rows : successors.all sysRowOk = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem sys_coverage : Coverage.syscallRows.all (fun r =>
    !regionPCs.contains r.1 && !regionPCs.contains (r.1 + 2) && !inH4 r.1 && r.1 != 0x400083) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem region_not_stop : regionPCs.all (fun p => Sub.Kept.fnOf p != 0x400083) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem region_reached : regionPCs.all ReleasePC.reached = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem crypto_calls : ReleasePC.cryptoCalls.all (fun r =>
    !larmPCs.contains r.2.2 && !ReqArm.recPCs.contains r.2.2 && !bootPCs.contains r.2.2 &&
      (!inH4 r.1 || inH4 r.2.2) && r.2.2 != 0x400083) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem dispatch : (rodataTarget (0x78 + 8 * 3)).toNat = 0x401dc5 ∧ inH4 0x401dc5 = true := by
  decide +kernel

/-- The three non-truncating `open` wrappers have one caller each. -/
def wrapCallerOk : Nat × Flow → Bool
  | (p, .call t _) => (t != 0x400370 || p == 0x400990) && (t != 0x400390 || p == 0x400a88) &&
      (t != 0x4003b0 || p == 0x400fdc)
  | _ => true

set_option maxRecDepth 16384 in
theorem wrap_callers : successors.all wrapCallerOk = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem wrap_fns : Sub.Kept.fnOf 0x400386 = 0x400370 ∧ Sub.Kept.fnOf 0x4003a6 = 0x400390 ∧
    Sub.Kept.fnOf 0x4003c6 = 0x4003b0 := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem call_targets : Sub.Kept.callTarget 0x400fdc = some 0x4003b0 ∧
    Sub.Kept.callTarget 0x400fce = some 0x400014 := by
  decide +kernel

/-! ## Membership -/

theorem not_mem_of_contains {l : List Nat} {x : Nat} (h : l.contains x = false) : x ∉ l :=
  ReqArm.not_mem_of_contains h

theorem region_of_boot {pc : Nat} (m : pc ∈ bootPCs) : pc ∈ regionPCs := by
  simp only [regionPCs, List.mem_append]; exact .inl (.inl (.inl m))

theorem region_of_larm {pc : Nat} (m : pc ∈ larmPCs) : pc ∈ regionPCs := by
  simp only [regionPCs, List.mem_append]; exact .inl (.inl (.inr m))

theorem region_of_rec {pc : Nat} (m : pc ∈ ReqArm.recPCs) : pc ∈ regionPCs := by
  simp only [regionPCs, List.mem_append]; exact .inl (.inr m)

theorem region_of_pro {pc : Nat} (m : pc ∈ ReqArm.proPCs) : pc ∈ regionPCs := by
  simp only [regionPCs, List.mem_append]; exact .inr m

theorem boot_of_main {pc : Nat} (m : pc ∈ bootMain) : pc ∈ bootPCs := by
  simp only [bootPCs, List.mem_append]; exact .inr m

theorem not_marker_of_region {pc : Nat} (m : pc ∈ regionPCs) : pc ∉ ReqArm.markerPCs := by
  have ok := List.all_eq_true.mp markers_apart.1 pc m
  simpa using ok

theorem not_marker_of_h4 {pc : Nat} (m : inH4 pc = true) : pc ∉ ReqArm.markerPCs := by
  intro mm
  have ok := List.all_eq_true.mp markers_apart.2 pc mm
  rw [m] at ok
  cases ok

theorem reached_of_region {pc : Nat} (m : pc ∈ regionPCs) : ReleasePC.reached pc = true :=
  List.all_eq_true.mp region_reached pc m

theorem main_ok {p : Nat} (m : p ∈ bootMain) :
    p ≠ 0x40000a ∧ p ≠ 0x400020 ∧ p ≠ 0x403af3 ∧ Sub.Kept.callTarget p ≠ some 0x400014 := by
  have a := List.all_eq_true.mp boot_main_pcs p m
  have b := List.all_eq_true.mp boot_no_rec p m
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at a b
  exact ⟨a.1.1, a.1.2, a.2, b⟩

/-! ## Stacks -/

/-- Below `gate_phase`, the `record_phase` frame's CALL targets `record_phase`. -/
theorem stack_phase' {cs : List CallFrame} (at_ : FnAt cs 0x4011a0) (linked : FnLinked cs) :
    ∃ g a b, cs = [g, a, b] ∧ callPC g = 0x400020 ∧ Sub.Kept.callTarget (callPC a) = some 0x400014 ∧
      callPC b = 0x40000a := by
  obtain ⟨g, a, b, cs', pg, _, pb⟩ := ReqArm.stack_phase at_ linked
  subst cs'
  have la : FnAt [a, b] (fnOf (callPC g)) := linked.1
  rw [pg, ReqArm.fn_main.2.1] at la
  exact ⟨g, a, b, rfl, pg, la, pb⟩

theorem stack_seal' {cs : List CallFrame} (at_ : FnAt cs 0x406580) (linked : FnLinked cs) :
    ∃ k g a b, cs = [k, g, a, b] ∧ callPC k = 0x403af3 ∧ callPC g = 0x400020 ∧
      Sub.Kept.callTarget (callPC a) = some 0x400014 ∧ callPC b = 0x40000a := by
  obtain ⟨k, g, a, b, cs', pk, pg, _, pb⟩ := ReqArm.stack_seal at_ linked
  subst cs'
  have la : FnAt [a, b] (fnOf (callPC g)) := linked.2.1
  rw [pg, ReqArm.fn_main.2.1] at la
  exact ⟨k, g, a, b, rfl, pk, pg, la, pb⟩

/-- In a non-truncating `open` wrapper, the top frame is its only caller's CALL. -/
theorem stack_wrap {cs : List CallFrame} {pc : Nat}
    (pcs : pc = 0x400386 ∨ pc = 0x4003a6 ∨ pc = 0x4003c6) (at_ : FnAt cs (fnOf pc)) :
    ∃ f rest, cs = f :: rest ∧ (callPC f ∈ bootMain ∨ callPC f = 0x400fdc) := by
  cases cs with
  | nil =>
    rcases pcs with rfl | rfl | rfl <;>
      first
        | (rw [wrap_fns.1] at at_; simp [FnAt, rootFns] at at_)
        | (rw [wrap_fns.2.1] at at_; simp [FnAt, rootFns] at at_)
        | (rw [wrap_fns.2.2] at at_; simp [FnAt, rootFns] at at_)
  | cons f rest =>
    refine ⟨f, rest, rfl, ?_⟩
    have tgt : Sub.Kept.callTarget (callPC f) = some (fnOf pc) := at_
    obtain ⟨c, mem⟩ := ReqArm.callTarget_mem tgt
    have ok := List.all_eq_true.mp wrap_callers _ mem
    simp only [wrapCallerOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    rcases pcs with rfl | rfl | rfl
    · rw [wrap_fns.1] at o1
      rcases o1 with bad | e
      · exact absurd rfl bad
      · exact .inl (by rw [e]; decide)
    · rw [wrap_fns.2.1] at o2
      rcases o2 with bad | e
      · exact absurd rfl bad
      · exact .inl (by rw [e]; decide)
    · rw [wrap_fns.2.2] at o3
      rcases o3 with bad | e
      · exact absurd rfl bad
      · exact .inr e

end Sub.Pid1OpenSites.Launch.OpenSite
end ProvableZdr.Gate.Proof
