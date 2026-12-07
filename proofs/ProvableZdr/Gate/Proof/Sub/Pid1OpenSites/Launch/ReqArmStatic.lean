import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility

/-! # Static facts behind `RequestWindowSite`

The REQ/END arm runs `0x400e89 .. 0x400eaf` in `gate_main`. Its only CALL, at `0x400e9d`, enters
`record_phase` with `edx = r12d`, the frame kind (2 for REQ, 6 for END). `record_phase` calls
`gate_phase` at `0x400020`, which dispatches on `edx - 1 ∈ {1, 5}` to `0x4011c7`. From there
`gate_phase` stays in `reqPCs`, the closure of `0x4011c7` under the measured successors (a CALL
continues at its continuation unless its callee never returns).

This is the method of `Sub.WeightsArm` (`weightsArmSite`, WEIGHTS arm), for the
REQ/END arm. The checks below are `decide +kernel` over the measured census:
* no site marker lies in the arm, in `record_phase`'s prologue, in `gate_phase`'s prologue or in
  `reqPCs`;
* the arm, the prologues and `reqPCs` are entered only along the expected edges;
* a live frame below a site marker determines the whole stack (`gate_main` is called only from
  `0x40000a`, `record_phase` only from `gate_main`, `gate_phase` only from `0x400020`, `gcm_seal`
  only from `0x403af3`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov

namespace Sub.Pid1OpenSites.Launch.ReqArm

open Sub.Kept

/-! ## Regions and census checks -/

def markerPCs : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document,
    ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
    ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]
def armPCs : List Nat := [0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x400ea2, 0x400ea5, 0x400eab, 0x400eaf]
def recPCs : List Nat := [0x400014, 0x400016, 0x400019, 0x400020]
def proPCs : List Nat := [
  0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
  0x4011b7, 0x4011ba, 0x4011c0]
def reqPCs : List Nat := [
  0x4011c7, 0x4011ca, 0x4011d1, 0x4011d8, 0x4011dc, 0x4011e3, 0x4011e6, 0x4011ed, 0x4011f3,
  0x4011f5, 0x4011f8, 0x4011fc, 0x4011ff, 0x401206, 0x40120e, 0x401212, 0x401219, 0x40121f,
  0x401223, 0x401229, 0x40122c, 0x40122f, 0x401236, 0x40123d, 0x401245, 0x40124a, 0x40124d,
  0x401250, 0x401253, 0x401256, 0x40125b, 0x40125d, 0x401263, 0x401266, 0x40126a, 0x40126c,
  0x40126f, 0x401270, 0x401273, 0x401276, 0x401279, 0x40127b, 0x40127e, 0x401280, 0x401283,
  0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b, 0x40129f, 0x4012a3, 0x4012a6,
  0x4012a8, 0x4030e0, 0x4030e2, 0x4030e6, 0x4030ec, 0x4030f0, 0x4030f5, 0x4030f8, 0x4030fa,
  0x403100, 0x403106, 0x40310c, 0x405713, 0x405718, 0x40571d, 0x405720, 0x4057dd, 0x4057e4,
  0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5]
def noRetFns : List Nat := [0x405e40, 0x405e30, 0x405e49, 0x405e1f, 0x405e60, 0x4003f0, 0x400083]

set_option maxRecDepth 16384 in
theorem markers_apart : (armPCs ++ recPCs ++ proPCs ++ reqPCs).all (· ∉ markerPCs) = true := by
  decide +kernel

def armEntryOk : Nat × Flow → Bool
  | (pc, .next ts) =>
      (pc == 0x400e89 || armPCs.contains pc || ts.all (· ∉ armPCs)) &&
      (!ts.contains 0x400e90 || pc == 0x400e89) && (!ts.contains 0x400e97 || pc == 0x400e90) &&
      (!ts.contains 0x400e9a || pc == 0x400e97) && (!ts.contains 0x400e9d || pc == 0x400e9a)
  | (_, .call t c) => !armPCs.contains t && (!armPCs.contains c || c == 0x400ea2)
  | (_, .syscall c) => !armPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_entry : successors.all armEntryOk = true := by decide +kernel

def armReturnOk : Nat × Flow → Bool
  | (pc, .call _ c) => c != 0x400ea2 || pc == 0x400e9d
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_return : successors.all armReturnOk = true := by decide +kernel

def reqStepOk (pc : Nat) : Bool :=
  match Sub.Kept.flowAt pc with
  | some (.next ts) => ts.all (· ∈ reqPCs)
  | some (.call t c) => reqPCs.contains c || noRetFns.contains t
  | some .ret => true
  | _ => false

set_option maxRecDepth 16384 in
theorem req_step : reqPCs.all reqStepOk = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem crypto_calls : ReleasePC.cryptoCalls.all (fun r =>
    !armPCs.contains r.2.2 && !recPCs.contains r.2.2 && (!reqPCs.contains r.1 || reqPCs.contains r.2.2) &&
      r.2.2 != 0x400083) = true := by
  decide +kernel

def regionPCs : List Nat := armPCs ++ recPCs ++ proPCs ++ reqPCs

def sysRowOk : Nat × Flow → Bool
  | (pc, .syscall c) =>
      !regionPCs.contains pc && !regionPCs.contains c && pc != 0x400083 && c != 0x400083
  | _ => true

set_option maxRecDepth 16384 in
theorem sys_rows : successors.all sysRowOk = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem sys_coverage : Coverage.syscallRows.all (fun r =>
    !regionPCs.contains r.1 && !regionPCs.contains (r.1 + 2) && r.1 != 0x400083) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem region_not_stop : regionPCs.all (fun p => Sub.Kept.fnOf p != 0x400083) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem region_reached : regionPCs.all ReleasePC.reached = true := by decide +kernel


theorem dispatch : (rodataTarget (0x78 + 8 * 1)).toNat = 0x4011c7 ∧
    (rodataTarget (0x78 + 8 * 5)).toNat = 0x4011c7 := by decide +kernel

set_option maxRecDepth 16384 in
theorem noRet_fns : successors.all (fun p => p.2 != .ret || !noRetFns.contains (fnOf p.1)) = true := by
  decide +kernel

/-- Callers of the functions above a site marker, and the SYSCALLs: none in `gate_main`,
`record_phase` or `gate_phase`. -/
def callerOk : Nat × Flow → Bool
  | (pc, .call t _) =>
      (t != 0x400980 || pc == 0x40000a) && (t != 0x4011a0 || pc == 0x400020) &&
      (t != 0x406580 || pc == 0x403af3) && (t != 0x400014 || fnOf pc == 0x400980) &&
      t != 0x400000
  | (pc, .syscall _) => ![0x400980, 0x400014, 0x4011a0].contains (fnOf pc)
  | _ => true

set_option maxRecDepth 16384 in
theorem callers : successors.all callerOk = true := by decide +kernel

/-- The census row at `0x400083` retires the stack. -/
def isRetire : StepKind → Bool
  | .ord (.retireConst _) _ => true
  | _ => false

set_option maxRecDepth 16384 in
theorem stop_retires : All.allEntries.all (fun p => p.1.toNat != 0x400083 || isRetire p.2) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem pro_next : proPCs.all (fun p => match Sub.Kept.flowAt p with
    | some (.next _) => true
    | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem phase_target : Sub.Kept.callTarget 0x400020 = some 0x4011a0 := by decide +kernel

set_option maxRecDepth 16384 in
theorem marker_fns : markerPCs.all (fun p => ReleasePC.reached p &&
    ([0x400980, 0x4011a0, 0x406580].contains (fnOf p) || p == 0x400083)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem fn_main : fnOf 0x40000a = 0x400000 ∧ fnOf 0x400020 = 0x400014 ∧ fnOf 0x403af3 = 0x4011a0 ∧
    fnOf 0x400e9d = 0x400980 := by
  decide +kernel

/-! ## Membership lemmas -/

theorem flowAt_mem {pc : Nat} {fl : Flow} (found : Sub.Kept.flowAt pc = some fl) : (pc, fl) ∈ successors := by
  unfold Sub.Kept.flowAt at found
  cases hf : successors.find? (·.1 == pc) with
  | none => rw [hf] at found; cases found
  | some p =>
    rw [hf] at found
    cases Option.some.inj found
    have mem := List.mem_of_find?_eq_some hf
    have key := List.find?_some hf
    simp only [beq_iff_eq] at key
    rw [← key]
    exact mem

theorem callTarget_mem {pc t : Nat} (found : Sub.Kept.callTarget pc = some t) : ∃ c, (pc, Flow.call t c) ∈ successors := by
  unfold Sub.Kept.callTarget at found
  cases hf : Sub.Kept.flowAt pc with
  | none => rw [hf] at found; cases found
  | some fl =>
    rw [hf] at found
    cases fl with
    | call t' c => cases Option.some.inj found; exact ⟨c, flowAt_mem hf⟩
    | next _ | ret | syscall _ | invalid => cases found

theorem callerOk_of {pc t : Nat} (found : Sub.Kept.callTarget pc = some t) : callerOk (pc, .call t 0) = true := by
  obtain ⟨c, mem⟩ := callTarget_mem found
  have ok := List.all_eq_true.mp callers _ mem
  simpa [callerOk] using ok

theorem not_mem_of_contains {l : List Nat} {x : Nat} (h : l.contains x = false) : x ∉ l :=
  fun m => by rw [List.contains_iff_mem.mpr m] at h; cases h

/-! ## The stack below a site marker -/

open Sub.Pid1Stack (callPC)

theorem fnAt_entry_nil {cs : List CallFrame} (at_ : FnAt cs 0x400000) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons f _ =>
    have ok := callerOk_of (at_ : Sub.Kept.callTarget (callPC f) = some 0x400000)
    simp [callerOk] at ok

/-- Below `gate_main` only the entry stub's CALL. -/
theorem stack_main {cs : List CallFrame} (at_ : FnAt cs 0x400980) (linked : FnLinked cs) :
    ∃ a, cs = [a] ∧ callPC a = 0x40000a := by
  cases cs with
  | nil => simp [FnAt, rootFns] at at_
  | cons a rest =>
    have ok := callerOk_of (at_ : Sub.Kept.callTarget (callPC a) = some 0x400980)
    simp only [callerOk, bne_iff_ne, ne_eq, Bool.and_eq_true] at ok
    have pc : callPC a = 0x40000a := by simpa using ok.1.1.1.1
    have below : FnAt rest (fnOf (callPC a)) := linked.1
    rw [pc, fn_main.1] at below
    exact ⟨a, by rw [fnAt_entry_nil below], pc⟩

/-- Below `record_phase` a CALL in `gate_main`, then the entry stub's CALL. -/
theorem stack_rec {cs : List CallFrame} (at_ : FnAt cs 0x400014) (linked : FnLinked cs) :
    ∃ a b, cs = [a, b] ∧ fnOf (callPC a) = 0x400980 ∧ callPC b = 0x40000a := by
  cases cs with
  | nil => simp [FnAt, rootFns] at at_
  | cons a rest =>
    have ok := callerOk_of (at_ : Sub.Kept.callTarget (callPC a) = some 0x400014)
    simp only [callerOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    have fn : fnOf (callPC a) = 0x400980 := by simpa using ok.1.2
    have below : FnAt rest (fnOf (callPC a)) := linked.1
    rw [fn] at below
    obtain ⟨b, rfl, pcb⟩ := stack_main below linked.2
    exact ⟨a, b, rfl, fn, pcb⟩

/-- Below `gate_phase` the CALL `0x400020`, then a CALL in `gate_main` and the entry stub's. -/
theorem stack_phase {cs : List CallFrame} (at_ : FnAt cs 0x4011a0) (linked : FnLinked cs) :
    ∃ g a b, cs = [g, a, b] ∧ callPC g = 0x400020 ∧ fnOf (callPC a) = 0x400980 ∧
      callPC b = 0x40000a := by
  cases cs with
  | nil => simp [FnAt, rootFns] at at_
  | cons g rest =>
    have ok := callerOk_of (at_ : Sub.Kept.callTarget (callPC g) = some 0x4011a0)
    simp only [callerOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    have pc : callPC g = 0x400020 := by simpa using ok.1.1.1.2
    have below : FnAt rest (fnOf (callPC g)) := linked.1
    rw [pc, fn_main.2.1] at below
    obtain ⟨a, b, rfl, fa, pcb⟩ := stack_rec below linked.2
    exact ⟨g, a, b, rfl, pc, fa, pcb⟩

/-- Below `gcm_seal` the CALL `0x403af3`, then `gate_phase`'s stack. -/
theorem stack_seal {cs : List CallFrame} (at_ : FnAt cs 0x406580) (linked : FnLinked cs) :
    ∃ k g a b, cs = [k, g, a, b] ∧ callPC k = 0x403af3 ∧ callPC g = 0x400020 ∧
      fnOf (callPC a) = 0x400980 ∧ callPC b = 0x40000a := by
  cases cs with
  | nil => simp [FnAt, rootFns] at at_
  | cons k rest =>
    have ok := callerOk_of (at_ : Sub.Kept.callTarget (callPC k) = some 0x406580)
    simp only [callerOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    have pc : callPC k = 0x403af3 := by simpa using ok.1.1.2
    have below : FnAt rest (fnOf (callPC k)) := linked.1
    rw [pc, fn_main.2.2.1] at below
    obtain ⟨g, a, b, rfl, pg, fa, pcb⟩ := stack_phase below linked.2
    exact ⟨k, g, a, b, rfl, pc, pg, fa, pcb⟩

/-! ## Site markers -/

theorem enterSite_selected {s : KernelState} {x : Site} (mark : enterSite s = some x) :
    Control.selected s ∧ s.RIP.toNat ∈ markerPCs := by
  have sel : s.external.current = some pid1 := by
    apply Classical.byContradiction
    intro other
    simp [enterSite, other] at mark
  have usr : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction
    intro other
    simp [enterSite, sel, other] at mark
  refine ⟨⟨sel, usr⟩, ?_⟩
  simp only [enterSite, sel, usr, bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ite_false] at mark
  generalize s.RIP.toNat = n at mark ⊢
  split at mark
  · exact List.mem_append_left _ ‹_›
  · split at mark <;> first | decide +kernel | cases mark

theorem enterSite_reqEnd {s : KernelState} (sel : Control.selected s) (pc : s.RIP.toNat = 0x400e89) :
    enterSite s = some (if s.regValue .r12 == 6 then .finish else .request) := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

theorem siteAt_snoc (h : List Edge) (e : Edge) (u : KernelState) :
    siteAt (h ++ [e]) u = (enterSite u).getD (siteAt h e.before) := by
  simp [siteAt, List.foldl_append]

theorem siteAt_of_enter {h : List Edge} {s : KernelState} {x : Site} (mark : enterSite s = some x) :
    siteAt h s = x := by
  simp [siteAt, mark]

theorem not_marker_of_region {pc : Nat} (mem : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs) :
    pc ∉ markerPCs := by
  have ok := List.all_eq_true.mp markers_apart pc mem
  simpa using ok

theorem region_of_arm {pc : Nat} (mem : pc ∈ armPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
  simp [mem]

theorem region_of_rec {pc : Nat} (mem : pc ∈ recPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
  simp [mem]

theorem region_of_pro {pc : Nat} (mem : pc ∈ proPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
  simp [mem]

theorem region_of_req {pc : Nat} (mem : pc ∈ reqPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
  simp [mem]

theorem reached_of_region {pc : Nat} (mem : pc ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs) :
    ReleasePC.reached pc = true :=
  List.all_eq_true.mp region_reached pc mem

theorem regionPCs_def : regionPCs = armPCs ++ recPCs ++ proPCs ++ reqPCs := rfl

end Sub.Pid1OpenSites.Launch.ReqArm
end ProvableZdr.Gate.Proof
