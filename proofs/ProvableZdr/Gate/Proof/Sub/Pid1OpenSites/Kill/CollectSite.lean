import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepDefs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArmStatic
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRet

/-! # `CollectSite`: the launch site in the collect loop

From the fork CALL 0x4037a5 (a site marker, `.launch`) to the loop's `je` at 0x403852, PID 1
passes no other marker (`collectPCs`). The walk goes back one PID-1 instruction at a time, by strong
induction on the history:

* at a plain PC, the last PID-1 instruction is at a predecessor in the region (`lastBranch`);
* at a CALL continuation (after the fork, the three closes and the sleep), the last PID-1
  instruction is the callee's RET, whose frame is the CALL in the region (`lastWrapperReturn`),
  and no edge since that CALL starts at a marker (`body_quiet`): a marker lies in `gate_main`,
  `gate_phase`, `seal` or `gate_stop`, while under the CALL PID 1 runs in the wrapper or in a
  function called from it (`FnTop`), and no wrapper of the three calls anything.

The edges in between start at no marker either: PID 1 is not selected, or it stands on the
target, which is no marker. So `siteAt` is the site at the earlier instruction (`siteAt_tail`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open NoChild Sub.Kept

/-! ## The folded site -/

theorem fold_quiet (tail : List Edge) (quiet : ∀ x ∈ tail, enterSite x.before = none) (init : Site) :
    tail.foldl (fun site e => (enterSite e.before).getD site) init = init := by
  induction tail generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, quiet x List.mem_cons_self, Option.getD_none]
    exact ih (fun y m => quiet y (List.mem_cons_of_mem _ m)) init

/-- Edges starting at no marker keep the site of the edge before them. -/
theorem siteAt_tail {pre tail : List Edge} {e : Edge} {s : KernelState} (off : enterSite s = none)
    (quiet : ∀ x ∈ tail, enterSite x.before = none) :
    siteAt (pre ++ e :: tail) s = siteAt pre e.before := by
  simp only [siteAt, off, Option.getD_none, List.foldl_append, List.foldl_cons, fold_quiet tail quiet]

theorem off_marker {s : KernelState} (off : s.RIP.toNat ∉ Launch.ReqArm.markerPCs) :
    enterSite s = none := by
  cases mark : enterSite s with
  | none => rfl
  | some y => exact absurd (Launch.ReqArm.enterSite_selected mark).2 off

theorem idle_quiet {x : Edge} {t : BitVec 64} (idle : idleAt x t)
    (off : t.toNat ∉ Launch.ReqArm.markerPCs) : enterSite x.before = none := by
  obtain ⟨_, ⟨ctx, shown, rip⟩, _⟩ := idle
  cases mark : enterSite x.before with
  | none => rfl
  | some y =>
    obtain ⟨sel, m⟩ := Launch.ReqArm.enterSite_selected mark
    have eq := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    have pc : x.before.RIP = t := (congrArg (·.RIP) eq).trans rip
    rw [pc] at m
    exact absurd m off

/-! ## `FnTop` from source facts -/

theorem parts_at {h s} (src : SourceFacts h s) : Parts h s :=
  ⟨src.machine, src.extra.prefixData src.machine, src.extra.noKvmDevice, src.extra.liveFrames,
    src.extra.stack, src.extra.stop, src.extra.pid1Frames, src.extra.pid1Frames.2.2.2.2, src.extra.pid1Calls⟩

theorem fnTop_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : FnTop h s :=
  fnTop_of_parts inv (parts_at src) fun split => parts_at (srcBefore src split)

/-! ## Under a wrapper CALL -/

private theorem prefix_step {body : List Edge} {e : Edge} {a' : List CallFrame}
    (whole : FrameInterval (body ++ [e]) a')
    (ih : ∀ b1 b2, body = b1 ++ b2 → ∃ a1, FrameInterval b1 a1) :
    ∀ b1 b2, body ++ [e] = b1 ++ b2 → ∃ a1, FrameInterval b1 a1 := by
  intro b1 b2 eq
  rcases List.eq_nil_or_concat b2 with rfl | ⟨b2', e', rfl⟩
  · rw [List.append_nil] at eq
    subst eq
    exact ⟨_, whole⟩
  · rw [List.concat_eq_append, ← List.append_assoc] at eq
    exact ih b1 b2' (List.append_singleton_inj.mp eq).1

theorem interval_prefix {body above} (fi : FrameInterval body above) :
    ∀ b1 b2, body = b1 ++ b2 → ∃ a1, FrameInterval b1 a1 := by
  induction fi with
  | start =>
    intro b1 b2 eq
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_, .start⟩
  | keep fi k ih => exact prefix_step (.keep fi k) ih
  | push fi p ih => exact prefix_step (.push fi p) ih
  | pop fi p ih => exact prefix_step (.pop fi p) ih

theorem interval_stack {preC : List Edge} {f : CallFrame} {older : List CallFrame}
    (push : stackChange f.edge = .push f) (below : callStack preC = older) {body above}
    (fi : FrameInterval body above) : callStack (preC ++ f.edge :: body) = above ++ f :: older := by
  induction fi with
  | start => rw [callStack_snoc, push, below]; rfl
  | @keep body above e _ k ih =>
    rw [show preC ++ f.edge :: (body ++ [e]) = (preC ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, ih, k]
    rfl
  | @push body above e g _ p ih =>
    rw [show preC ++ f.edge :: (body ++ [e]) = (preC ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, ih, p]
    rfl
  | @pop body above e g _ p ih =>
    rw [show preC ++ f.edge :: (body ++ [e]) = (preC ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, ih, p]
    rfl

theorem linked_suffix : ∀ (l1 : List CallFrame) {l2 : List CallFrame}, FnLinked (l1 ++ l2) → FnLinked l2
  | [], _, h => h
  | _ :: rest, _, h => linked_suffix rest h.2

/-- The wrappers the walk crosses: fork, close and clock_nanosleep. -/
def crossFns : List Nat := [0x400200, 0x400220, 0x400330]

theorem markers_outside : ∀ p ∈ Launch.ReqArm.markerPCs, fnOf p ∉ crossFns := by decide +kernel

theorem calls_outside : ∀ row ∈ gateCallSites, fnOf row.pc.toNat ∉ crossFns := by decide +kernel

/-- No edge since a CALL into one of the three wrappers, still live, starts at a marker. -/
theorem body_quiet {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {f : CallFrame}
    {older : List CallFrame} (stack : callStack h = f :: older) {W : Nat}
    (target : Sub.Kept.callTarget (Sub.Pid1Stack.callPC f) = some W) (cross : W ∈ crossFns) :
    ∃ preC body, h = preC ++ f.edge :: body ∧ ∀ x ∈ body, enterSite x.before = none := by
  obtain ⟨preC, body, split, push, below, fi⟩ := callStack_interval (above := []) stack
  refine ⟨preC, body, split, fun x mem => ?_⟩
  obtain ⟨b1, b2, rfl⟩ := List.append_of_mem mem
  cases mark : enterSite x.before with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨sel, mm⟩ := Launch.ReqArm.enterSite_selected mark
    obtain ⟨a1, fi1⟩ := interval_prefix fi b1 (x :: b2) rfl
    have cs := interval_stack push below fi1
    have hsplit : h = (preC ++ f.edge :: b1) ++ x :: b2 := by rw [split]; simp
    obtain ⟨v, arch⟩ := inv.prefix (preC ++ f.edge :: b1).length x (by rw [hsplit]; simp)
    have inv1 : Invariant installed (preC ++ f.edge :: b1) x.before v := by
      rw [hsplit, List.take_left] at arch; exact arch
    have top := fnTop_at inv1 (srcBefore src hsplit)
    have okM := List.all_eq_true.mp Launch.ReqArm.marker_fns _ mm
    simp only [Bool.and_eq_true] at okM
    have at_ := top.top _ (Sub.Kept.here_capture sel) okM.1
    rw [cs] at at_
    rcases List.eq_nil_or_concat a1 with rfl | ⟨a', f', rfl⟩
    · simp only [List.nil_append, FnAt] at at_
      rw [target] at at_
      have hW : W = fnOf x.before.RIP.toNat := Option.some.inj at_
      exact markers_outside _ mm (hW ▸ cross)
    · have linked := top.linked
      rw [cs, List.concat_eq_append, List.append_assoc, List.singleton_append] at linked
      have l2 := (linked_suffix a' linked).1
      simp only [FnAt] at l2
      rw [target] at l2
      have hW : W = fnOf (Sub.Pid1Stack.callPC f') := Option.some.inj l2
      have mem' : f' ∈ callStack (preC ++ f.edge :: b1) := by rw [cs]; simp
      obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem'
      obtain ⟨row, rmem, pc, _⟩ := gateCallSite_of_length len
      have inW : fnOf row.pc.toNat ∈ crossFns := by
        rw [← pc]; exact hW ▸ cross
      exact calls_outside row rmem inW

/-! ## The region -/

/-- From the fork CALL to the loop's `je`. -/
def collectPCs : List Nat := [0x4037a5, 0x4037aa, 0x4037ad, 0x4037b3, 0x4037b9, 0x4037bc, 0x4037c3,
  0x4037ca, 0x4037d4, 0x4037d7, 0x4037d9, 0x4037de, 0x4037e1, 0x4037e7, 0x4037ee, 0x4037f8, 0x4037fb,
  0x4037fd, 0x403802, 0x403805, 0x40380b, 0x403812, 0x40381c, 0x40381f, 0x403821, 0x403826, 0x403829,
  0x40382f, 0x403837, 0x40383f, 0x403844, 0x403847, 0x403849, 0x40384e, 0x403852]

/-- The CALL continuations of the region, with their CALLs. -/
def contRows : List (Nat × Nat) :=
  [(0x4037aa, 0x4037a5), (0x4037de, 0x4037d9), (0x403802, 0x4037fd), (0x403826, 0x403821),
   (0x40384e, 0x403849)]

def plainPCs : List Nat := collectPCs.filter fun t => t != 0x4037a5 && !(contRows.map Prod.fst).contains t

/-- The checks of `lastWrapperReturn`. -/
def WrapRows (t : Nat) : Prop :=
  0x400000 < t ∧ t < 0x407000 ∧ gateDirectSources t = [] ∧ t ∉ ReleasePC.repeatString ∧
    t ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ t) ∧
    (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ t) ∧ (∀ p ∈ (previousStart t).toList, gateCallLength p = some 5)

instance (t : Nat) : Decidable (WrapRows t) := by unfold WrapRows; infer_instance

theorem split_ok : ∀ t ∈ collectPCs, t = 0x4037a5 ∨ t ∈ plainPCs ∨ t ∈ contRows.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem plain_ok : ∀ t ∈ plainPCs, BackW t ∧ t ∉ Launch.ReqArm.markerPCs ∧ ∀ p ∈ preds t, p ∈ collectPCs := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem cont_ok : ∀ r ∈ contRows, WrapRows r.1 ∧ r.1 ∉ Launch.ReqArm.markerPCs ∧ r.2 ∈ collectPCs ∧
    (∀ row ∈ gateCallSites, row.pc.toNat + row.form.length = r.1 → row.pc.toNat = r.2) ∧
    (Sub.Kept.callTarget r.2).any (fun W => crossFns.contains W) = true := by
  decide +kernel

theorem rets_off : ∀ m ∈ Launch.ReqArm.markerPCs, 0x400000 ≤ m → m < 0x407000 →
    Qemu.image.byte (0x23000 + (m - 0x400000)) ≠ 0xc3 := by decide +kernel

theorem fork_marker {s : KernelState} (sel : Control.selected s) (pc : s.RIP.toNat = 0x4037a5) :
    enterSite s = some .launch := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

/-! ## The walk -/

theorem collect_back (n : Nat) : ∀ {h s w}, h.length = n → Invariant installed h s w →
    SourceFacts h s → Control.selected s → s.RIP.toNat ∈ collectPCs → siteAt h s = .launch := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h s w len inv src sel mem
    rcases split_ok _ mem with fork | plain | cont
    · exact Launch.ReqArm.siteAt_of_enter (fork_marker sel fork)
    · -- a plain PC: the last PID-1 instruction is at a predecessor
      obtain ⟨⟨lo, hi, saved, single, table, crypto⟩, off, back⟩ := plain_ok _ plain
      obtain ⟨pre, e, idle, v, i, split, before, run, on, ran, _, quiet, origin⟩ :=
        lastBranch inv src.extra.transfers src.prefixMachine lo hi saved single table
          crypto ⟨_, Control.activeContext sel.1 sel.2, rfl⟩
      have pmem : e.before.RIP.toNat ∈ preds s.RIP.toNat := by
        unfold preds
        rcases origin with adj | listed
        · simp [adj]
        · simp [listed]
      have site : siteAt h s = siteAt pre e.before := by
        rw [split]
        exact siteAt_tail (off_marker off) fun x m => idle_quiet (quiet x m) off
      rw [site]
      exact ih pre.length (by rw [← len, split]; simp) rfl before (srcBefore src split) on
        (back _ pmem)
    · -- a CALL continuation: the callee's RET, then its CALL
      obtain ⟨⟨t, c⟩, rmem, tEq⟩ := List.mem_map.mp cont
      change t = s.RIP.toNat at tEq
      subst tEq
      obtain ⟨wrap, off, cmem, sites, tgt⟩ := cont_ok _ rmem
      dsimp only at wrap off cmem sites tgt
      obtain ⟨pre, r, idle, v, i, f, older, split, before, _, on, _, _, op, stack, _, cont, quiet⟩ :=
        lastWrapperReturn inv src wrap ⟨_, Control.activeContext sel.1 sel.2, rfl⟩
      obtain ⟨_, _, _, onC, _, len'⟩ := callStack_origin (by rw [stack]; exact List.mem_cons_self)
      have sum := MTruncate.cont_toNat len'
      rw [cont] at sum
      obtain ⟨row, rowMem, rowPc, rowLen⟩ := gateCallSite_of_length len'
      have callAt : f.edge.before.RIP.toNat = c := by
        rw [rowPc]
        exact sites row rowMem (by rw [← rowPc, rowLen]; exact sum.symm)
      obtain ⟨W, tW, cW⟩ : ∃ W, Sub.Kept.callTarget c = some W ∧ W ∈ crossFns := by
        cases ct : Sub.Kept.callTarget c with
        | none => rw [ct] at tgt; cases tgt
        | some W =>
          rw [ct] at tgt
          exact ⟨W, rfl, List.contains_iff_mem.mp (by simpa using tgt)⟩
      have retOff : r.before.RIP.toNat ∉ Launch.ReqArm.markerPCs := fun m =>
        rets_off _ m op.1 op.2.1 op.2.2
      obtain ⟨preC, body, splitC, quietB⟩ :=
        body_quiet before (srcBefore src split) stack (W := W) (by change Sub.Kept.callTarget f.edge.before.RIP.toNat = _; rw [callAt]; exact tW) cW
      have site : siteAt h s = siteAt preC f.edge.before := by
        rw [split, siteAt_tail (off_marker off) fun x m => idle_quiet (quiet x m) off, splitC]
        exact siteAt_tail (off_marker retOff) quietB
      rw [site]
      obtain ⟨v', arch⟩ := before.prefix preC.length f.edge (by rw [splitC]; simp)
      have invC : Invariant installed preC f.edge.before v' := by simpa [splitC] using arch
      have srcC : SourceFacts preC f.edge.before := srcBefore (srcBefore src split) splitC
      exact ih preC.length (by rw [← len, split, splitC]; simp) rfl invC srcC onC
        (by rw [callAt]; exact cmem)

/-- `CollectSite` at a state with source facts. -/
theorem collectSite_at : Launch.CollectSiteAt := fun inv src sel pc =>
  collect_back _ rfl inv src sel (by rw [pc]; decide)

/-- `CollectSite` from source facts at every reachable state. -/
theorem collectSite_of (facts : Facts) : Launch.CollectSite := fun inv sel pc =>
  collectSite_at inv (facts inv) sel pc

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
