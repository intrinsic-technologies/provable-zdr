import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # Static facts behind `WeightsArmSite`

The WEIGHTS arm runs `0x400da8 .. 0x400e2a` in `gate_main`. Its only CALL, at `0x400dbe`, enters
`record_phase` with `edx = 3`. `record_phase` calls `gate_phase` at `0x400020`, which dispatches on
`edx - 1 = 2` to `0x40133a`. From there `gate_phase` stays in `rwPCs`, the closure of `0x40133a` under
the measured successors: a CALL continues at its continuation unless its callee never returns.

The checks below are `decide +kernel` over the measured census (`successors`, `cryptoCalls`):
* no site marker lies in the arm, in `record_phase`'s prologue, in `gate_phase`'s prologue or in
  `rwPCs`;
* the arm, the prologues and `rwPCs` are entered only along the expected edges;
* a live frame below a site marker determines the whole stack (`gate_main` is called only from
  `0x40000a`, `record_phase` only from `gate_main`, `gate_phase` only from `0x400020`, `gcm_seal`
  only from `0x403af3`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov

namespace Sub.WeightsArm

open Sub.Kept

/-! ## Regions -/

/-- The PCs where `enterSite` can name a site. -/
def markerPCs : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document,
    ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd,
    ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]

/-- The WEIGHTS arm after its marker `0x400da8`, up to the jump `0x400e2a`. -/
def armPCs : List Nat := [
  0x400daf, 0x400db6, 0x400dbb, 0x400dbe, 0x400dc3, 0x400dc8, 0x400dca, 0x400dcd, 0x400dd4,
  0x400dd8, 0x400dda, 0x400ddd, 0x400de0, 0x400de3, 0x400de5, 0x400de9, 0x400deb, 0x400df2,
  0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d, 0x400e11, 0x400e15,
  0x400e18, 0x400e1a, 0x400e1d, 0x400e23, 0x400e2a]

/-- `record_phase` up to its CALL of `gate_phase`. -/
def recPCs : List Nat := [0x400014, 0x400016, 0x400019, 0x400020]

/-- `gate_phase` up to its indexed jump. -/
def proPCs : List Nat := [
  0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
  0x4011b7, 0x4011ba, 0x4011c0]

/-- `gate_phase` from the WEIGHTS entry `0x40133a`: the closure under measured successors. -/
def rwPCs : List Nat := [
  0x40133a, 0x401341, 0x401347, 0x40134d, 0x401350, 0x40135b, 0x401363, 0x401367, 0x40136d,
  0x401374, 0x40137b, 0x401383, 0x401386, 0x40138b, 0x401392, 0x401395, 0x401398, 0x40139d,
  0x4013a0, 0x4013a2, 0x4013a8, 0x4013ab, 0x4013ae, 0x4013b2, 0x4013b4, 0x4013b7, 0x4013c0,
  0x4013c3, 0x4013c6, 0x4013c9, 0x4013cb, 0x4013ce, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db,
  0x4013df, 0x4013e3, 0x4013e7, 0x4013eb, 0x4013ef, 0x4013f3, 0x4013f6, 0x4013f8, 0x402bd8,
  0x402bda, 0x403111, 0x403115, 0x40311b, 0x40311d, 0x40311f, 0x403122, 0x403128, 0x40312d,
  0x403135, 0x40313a, 0x40313c, 0x40313f, 0x403145, 0x40314f, 0x403157, 0x403161, 0x403169,
  0x403173, 0x40317b, 0x403185, 0x40318d, 0x403198, 0x4031a0, 0x4031a7, 0x4031ad, 0x4031b5,
  0x4031ba, 0x4031bd, 0x4031c3, 0x4031c5, 0x4031cb, 0x4031d2, 0x4031e0, 0x4031e3, 0x4031e6,
  0x4031e9, 0x4031ee, 0x4031f2, 0x4031f4, 0x4031f7, 0x4031fd, 0x403200, 0x403206, 0x403209,
  0x40320c, 0x40320e, 0x403214, 0x403216, 0x40321c, 0x403221, 0x403227, 0x40322e, 0x403235,
  0x40323c, 0x403243, 0x40324a, 0x403251, 0x403258, 0x40325f, 0x403266, 0x40326d, 0x403274,
  0x40327b, 0x403282, 0x403289, 0x403290, 0x403297, 0x40329e, 0x4032a8, 0x4032ab, 0x4032ad,
  0x4032b2, 0x4032b5, 0x4032bb, 0x4032c2, 0x405725, 0x40572a, 0x40572c, 0x40572f, 0x4057dd,
  0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5, 0x405d9a,
  0x405d9f, 0x405da1, 0x405da4]

/-- Functions without a RET: the panic chain and `gate_stop`. -/
def noRetFns : List Nat := [0x405e40, 0x405e30, 0x405e49, 0x405e1f, 0x405e60, 0x4003f0, 0x400083]

/-! ## Census checks -/

set_option maxRecDepth 16384 in
theorem markers_apart : (armPCs ++ recPCs ++ proPCs ++ rwPCs).all (· ∉ markerPCs) = true := by
  decide +kernel

/-- Successors outside the arm's head never enter the arm; the two PCs carrying `edx = 3` are
entered only from their predecessor. -/
def armEntryOk : Nat × Flow → Bool
  | (pc, .next ts) =>
      (pc == 0x400da8 || armPCs.contains pc || ts.all (· ∉ armPCs)) &&
      (!ts.contains 0x400dbb || pc == 0x400db6) && (!ts.contains 0x400dbe || pc == 0x400dbb)
  | (_, .call t c) => !armPCs.contains t && (!armPCs.contains c || c == 0x400dc3)
  | (_, .syscall c) => !armPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_entry : successors.all armEntryOk = true := by decide +kernel

/-- The only CALL returning into the arm is `0x400dbe`. -/
def armReturnOk : Nat × Flow → Bool
  | (pc, .call _ c) => c != 0x400dc3 || pc == 0x400dbe
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_return : successors.all armReturnOk = true := by decide +kernel

/-- `record_phase`'s prologue is entered at `0x400014` only by a CALL and continued by
fallthrough. -/
def recEntryOk : Nat × Flow → Bool
  | (pc, .next ts) =>
      !ts.contains 0x400014 && (!ts.contains 0x400016 || pc == 0x400014) &&
      (!ts.contains 0x400019 || pc == 0x400016) && (!ts.contains 0x400020 || pc == 0x400019)
  | (_, .call t c) => !recPCs.contains c && (t == 0x400014 || !recPCs.contains t)
  | (_, .syscall c) => !recPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem rec_entry : successors.all recEntryOk = true := by decide +kernel

/-- The successors of `rwPCs` stay in `rwPCs`. A CALL continues in `rwPCs` unless its callee has no
RET. -/
def rwStepOk (pc : Nat) : Bool :=
  match Sub.Kept.flowAt pc with
  | some (.next ts) => ts.all (· ∈ rwPCs)
  | some (.call t c) => rwPCs.contains c || noRetFns.contains t
  | some .ret => true
  | _ => false

set_option maxRecDepth 16384 in
theorem rw_step : rwPCs.all rwStepOk = true := by decide +kernel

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

set_option maxRecDepth 16384 in
theorem crypto_calls : ReleasePC.cryptoCalls.all (fun r =>
    !armPCs.contains r.2.2 && !recPCs.contains r.2.2 && (!rwPCs.contains r.1 || rwPCs.contains r.2.2) &&
      r.2.2 != 0x400083) = true := by
  decide +kernel

/-- The PCs of the four regions. -/
def regionPCs : List Nat := armPCs ++ recPCs ++ proPCs ++ rwPCs

/-- No SYSCALL lies in the regions or at `0x400083`, and none returns into them. -/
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
theorem region_not_stop : regionPCs.all (fun p => fnOf p != 0x400083) = true := by decide +kernel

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
theorem region_reached : (armPCs ++ recPCs ++ proPCs ++ rwPCs).all ReleasePC.reached = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem fn_facts : fnOf 0x40000a = 0x400000 ∧ fnOf 0x400020 = 0x400014 ∧ fnOf 0x403af3 = 0x4011a0 ∧
    fnOf 0x400dbe = 0x400980 := by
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
    rw [pc, fn_facts.1] at below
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
    rw [pc, fn_facts.2.1] at below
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
    rw [pc, fn_facts.2.2.1] at below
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

theorem enterSite_weights {s : KernelState} (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    enterSite s = some .weights := by
  have n : s.RIP.toNat = 0x400da8 := by rw [pc]; rfl
  simp [enterSite, sel.1, sel.2, n, ReleasePC.failHeaders]

theorem siteAt_snoc (h : List Edge) (e : Edge) (u : KernelState) :
    siteAt (h ++ [e]) u = (enterSite u).getD (siteAt h e.before) := by
  simp [siteAt, List.foldl_append]

theorem siteAt_of_enter {h : List Edge} {s : KernelState} {x : Site} (mark : enterSite s = some x) :
    siteAt h s = x := by
  simp [siteAt, mark]

theorem not_marker_of_region {pc : Nat} (mem : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs) :
    pc ∉ markerPCs := by
  have ok := List.all_eq_true.mp markers_apart pc mem
  simpa using ok

end Sub.WeightsArm
end ProvableZdr.Gate.Proof
