import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310

/-! The decoder's head result stays in RDI except across its calls to Dec::take,
where the code saves it in R15. Each case uses the result object in the actual caller frame. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept Sub.Kept.SlotLoops
open Sub.Pid1Stack (rspIn rsp_in_of_selected)

private structure HeadCaller where
  call : Nat
  rsp : Nat
  offset : Nat
  deriving DecidableEq

private def headCallers : List HeadCaller :=
  [⟨0x406073, 0x447990, 8⟩, ⟨0x4062bd, 0x4479a0, 8⟩, ⟨0x406320, 0x4479a0, 0⟩]

private def headSave : List Nat := [0x405f27, 0x405f61, 0x405f9a]
private def headRestore : List Nat := [0x405f53, 0x405f85, 0x405fbe, 0x405ff4]
private def headTake : List Nat := [0x405f35, 0x405f6f, 0x405fa8]

private def headArgument (c : Nat) : Row where
  anchors := Span.at c :: headRestore.map (fun k => Span.at k [c])
  live := [⟨0x405e70, 0x405f27, [c]⟩, ⟨0x405f56, 0x405f61, [c]⟩,
    ⟨0x405f88, 0x405f9a, [c]⟩, ⟨0x405fc1, 0x405fe3, [c]⟩, ⟨0x405ff7, 0x405ffb, [c]⟩]
  regs := [.rdi]

private def headSaved (c : Nat) : Row where
  anchors := headSave.map (fun k => Span.at k [c])
  live := [⟨0x405f2a, 0x405f53, [c]⟩, ⟨0x405f64, 0x405f85, [c]⟩,
    ⟨0x405f9d, 0x405fbe, [c]⟩, ⟨0x405fef, 0x405ff4, [c]⟩] ++
    headTake.map (fun take => ⟨0x406010, 0x40604a, [take, c]⟩)
  regs := [.r15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem headRows : ∀ row ∈ headCallers,
    (headArgument row.call).closed = true ∧ (headSaved row.call).closed = true := by
  intro row member
  simp only [headCallers, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    refine ⟨Row.closed_of_live rfl (by decide +kernel) ?_, Row.closed_of_live rfl (by decide +kernel) ?_⟩
  all_goals
    conv => lhs; arg 1; simp only [headArgument, headSaved, headTake, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    kept_spans

private def HeadCaller.setupPC (row : HeadCaller) : Nat := row.call - (if row.offset = 0 then 3 else 5)
private def HeadCaller.address (row : HeadCaller) : Nat := row.rsp + row.offset

private theorem headSetup {row} (listed : row ∈ headCallers) :
    OwnStep row.setupPC (fun s u =>
      u.regValue .rdi = s.regValue .rsp + BitVec.ofNat 64 row.offset ∧ Keeps [.rsp] s u) := by
  simp only [headCallers, List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ownStep_keep F406060.row40606e rfl _ (by decide) fun eff => eff.writes
  · exact ownStep_keep F4062b0.row4062b8 rfl _ (by decide) fun eff => eff.writes
  · exact ownStep_keep F406310.row40631d rfl _ (by decide) (fun {t u bits} eff => by
      have written : u.regValue .rdi = t.regValue .rsp := eff.writes
      change u.regValue .rdi = t.regValue .rsp + (0 : BitVec 64)
      bv_omega)

private theorem headCallValue {row h s w i u es} (listed : row ∈ headCallers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (ip : s.RIP.toNat = row.call) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = BitVec.ofNat 64 row.address := by
  have check : ∀ r ∈ headCallers, PrevOK (r.setupPC, r.call) = true ∧
      rspIn r.call = (r.rsp, r.rsp) ∧
      regsOK {anchors := [], live := [], regs := [.rdi]} r.call = true := by decide +kernel
  obtain ⟨prev, point, keep⟩ := check _ listed
  obtain ⟨_, e, _, _, _, _, _, _, _, ⟨write, rsp⟩, cap⟩ :=
    prev_step_with_src inv src on ip prev (headSetup listed)
  have bound := rsp_in_of_selected src.extra.pid1Frames.2.1 on
  rw [ip, point] at bound
  have reg : s.regValue .rsp = BitVec.ofNat 64 row.rsp := by
    have eq : (s.regValue .rsp).toNat = row.rsp := Nat.le_antisymm bound.2 bound.1
    have small : row.rsp < 2^64 := eq ▸ (s.regValue .rsp).isLt
    apply BitVec.eq_of_toNat_eq
    rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have unchanged : e.before.regValue .rsp = s.regValue .rsp :=
    ((reg_of_cap cap .rsp).trans (rsp .rsp (by simp))).symm
  rw [own_regs (ip.symm ▸ keep) inv on rfl step .rdi (by simp), reg_of_cap cap .rdi, write, unchanged, reg]
  exact (BitVec.ofNat_add _ _).symm

private theorem headSaveEffect {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (member : s.RIP.toNat ∈ headSave) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .rdi := by
  simp only [headSave, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with pc | pc | pc
  · exact (F405e70.row405f27.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes
  · exact (F405e70.row405f61.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes
  · exact (F405e70.row405f9a.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes

private theorem headRestoreEffect {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (member : s.RIP.toNat ∈ headRestore) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .r15 := by
  simp only [headRestore, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with pc | pc | pc | pc
  · exact (F405e70.row405f53.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes
  · exact (F405e70.row405f85.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes
  · exact (F405e70.row405fbe.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes
  · exact (F405e70.row405ff4.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1.writes

private def HeadCaller.Values (row : HeadCaller) (h : List Edge) (s : KernelState) : Prop :=
  ((∃ p ∈ (headArgument row.call).live, onSpan h (ThreadContext.capture s) p) →
      s.regValue .rdi = BitVec.ofNat 64 row.address) ∧
  ((∃ p ∈ (headSaved row.call).live, onSpan h (ThreadContext.capture s) p) →
      s.regValue .r15 = BitVec.ofNat 64 row.address)

private theorem headSaveLive {row pc} (listed : row ∈ headCallers) (store : pc ∈ headSave)
    {h : List Edge} {s : KernelState} (ip : s.RIP.toNat = pc) (chain : [row.call] <+: callSites h) :
    ∃ p ∈ (headArgument row.call).live, onSpan h (ThreadContext.capture s) p := by
  have span : ∀ r ∈ headCallers, ∀ pc ∈ headSave,
      ∃ p ∈ (headArgument r.call).live, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain = [r.call] := by decide
  obtain ⟨p, member, lo, hi, eq⟩ := span _ listed _ store
  exact ⟨p, member, ip.symm ▸ lo, ip.symm ▸ hi, eq.symm ▸ chain⟩

private theorem headRestoreLive {row pc} (listed : row ∈ headCallers) (store : pc ∈ headRestore)
    {h : List Edge} {s : KernelState} (ip : s.RIP.toNat = pc) (chain : [row.call] <+: callSites h) :
    ∃ p ∈ (headSaved row.call).live, onSpan h (ThreadContext.capture s) p := by
  have span : ∀ r ∈ headCallers, ∀ pc ∈ headRestore,
      ∃ p ∈ (headSaved r.call).live, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain = [r.call] := by decide
  obtain ⟨p, member, lo, hi, eq⟩ := span _ listed _ store
  exact ⟨p, member, ip.symm ▸ lo, ip.symm ▸ hi, eq.symm ▸ chain⟩

private theorem headValue_ind {row} (listed : row ∈ headCallers) (n : Nat) :
    ∀ {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s → Control.selected s →
      row.Values h s := by
  induction n with
  | zero =>
    intro h s w len inv src on
    have no_anchor {r : Row} (closed : r.closed = true) (bytes : r.bytes = []) (dead : r.dead = [])
        (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : False := by
      obtain ⟨_, _, _, _, _, cut, _⟩ := holds_of_src closed bytes dead inv src _ (here_capture on) live
      rw [cut] at len; simp at len
    exact ⟨fun live => (no_anchor (headRows _ listed).1 rfl rfl live).elim,
      fun live => (no_anchor (headRows _ listed).2 rfl rfl live).elim⟩
  | succ n ih =>
    intro h s w len inv src on
    constructor
    · intro live
      obtain ⟨pre, e, v, tail, j, cut, old, dec, selected, anchor, regs, _⟩ :=
        holds_of_src (headRows _ listed).1 rfl rfl inv src _ (here_capture on) live
      have sf := src_prefix src cut
      have run := (after_edge (cut ▸ inv.reached)).1
      rw [dec] at run
      have lt : pre.length ≤ n := by rw [cut] at len; simp at len; omega
      rw [show s.regValue .rdi = (ThreadContext.capture s).get .rdi from rfl, regs .rdi (by simp [headArgument])]
      rcases anchor with ⟨_, p, pm, atP⟩ | ⟨_, pm, _⟩
      · simp only [headArgument, List.mem_cons] at pm
        rcases pm with rfl | rest
        · obtain ⟨ip, _⟩ := rip_of_on atP
          exact headCallValue listed old sf selected ip run
        · obtain ⟨pc, mem, rfl⟩ := List.mem_map.mp rest
          obtain ⟨ip, chain⟩ := rip_of_on atP
          exact (headRestoreEffect old selected (ip ▸ mem) run).trans
            ((ih lt old sf selected).2 (headRestoreLive listed mem ip chain))
      · simp [headArgument] at pm
    · intro live
      obtain ⟨pre, e, v, tail, j, cut, old, dec, selected, anchor, regs, _⟩ :=
        holds_of_src (headRows _ listed).2 rfl rfl inv src _ (here_capture on) live
      have sf := src_prefix src cut
      have run := (after_edge (cut ▸ inv.reached)).1
      rw [dec] at run
      have lt : pre.length ≤ n := by rw [cut] at len; simp at len; omega
      rw [show s.regValue .r15 = (ThreadContext.capture s).get .r15 from rfl, regs .r15 (by simp [headSaved])]
      rcases anchor with ⟨_, p, pm, atP⟩ | ⟨_, pm, _⟩
      · change p ∈ headSave.map (fun k => Span.at k [row.call]) at pm
        obtain ⟨pc, mem, rfl⟩ := List.mem_map.mp pm
        obtain ⟨ip, chain⟩ := rip_of_on atP
        exact (headSaveEffect old selected (ip ▸ mem) run).trans
          ((ih lt old sf selected).1 (headSaveLive listed mem ip chain))
      · simp [headSaved] at pm

private def headResultReg (pc : Nat) : X86.Syntax.Reg :=
  if pc == 0x405ff7 then .r15 else .rdi

private def headResultRow (c pc : Nat) : Row :=
  if pc == 0x405ff7 then headSaved c else headArgument c

private theorem headCallerRow {c ret : Nat} (member : (c, .call 0x405e70 ret) ∈ successors) :
    ∃ r ∈ headCallers, r.call = c ∧ ret = r.call + 5 := by
  have all : successors.all (fun r => match r.2 with
    | .call 0x405e70 ret => headCallers.any (fun a => a.call == r.1 && ret == a.call + 5)
    | _ => true) = true := by decide +kernel
  have checked := List.all_eq_true.mp all _ member
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at checked
  exact checked

private theorem headPointerInput {h s w r q} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (listed : r ∈ headCallers) (pair : q ∈ headPointerPairs)
    (ip : s.RIP.toNat = q.1) (chain : [r.call] <+: callSites h) :
    s.regValue (headResultReg q.2) = BitVec.ofNat 64 r.address := by
  have spans : ∀ row ∈ headCallers, ∀ p ∈ headPointerPairs,
      ∃ a ∈ (headResultRow row.call p.2).live, a.lo ≤ p.1 ∧ p.1 ≤ a.hi ∧ a.chain = [row.call] := by
    decide +kernel
  obtain ⟨p, m, lo, hi, eq⟩ := spans _ listed _ pair
  have bound := headValue_ind listed h.length (Nat.le_refl _) inv src on
  have live : ∃ a ∈ (headResultRow r.call q.2).live, onSpan h (ThreadContext.capture s) a :=
    ⟨p, m, ip.symm ▸ lo, ip.symm ▸ hi, eq.symm ▸ chain⟩
  unfold headResultRow at live
  split at live
  · rename_i yes
    simpa [headResultReg, yes] using bound.2 live
  · rename_i no
    simpa [headResultReg, no] using bound.1 live

theorem headPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : (s.RIP.toNat, u.RIP.toNat) ∈ headPointerPairs) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have sources : ∀ p ∈ headPointerPairs, ReleasePC.reached p.1 = true ∧ fnOf p.1 = 0x405e70 ∧
      gateKeepsFrames p.1 = true ∧ regsOK { anchors := [], live := [], regs := [headResultReg p.2] } p.1 = true := by
    decide +kernel
  obtain ⟨real, fn, stays, regs⟩ := sources _ pair
  obtain ⟨f, first, caller⟩ := selectedCaller inv src on real fn (by decide)
  obtain ⟨r, listed, pc, ret⟩ := headCallerRow caller
  obtain ⟨tail, head⟩ := List.head?_eq_some_iff.mp first
  have chain : [r.call] <+: callSites h := by
    rw [callSites, head, List.map_cons, pc]
    exact ⟨_, rfl⟩
  have value := headPointerInput inv src on listed pair rfl chain
  have keep := own_regs regs inv on rfl step (headResultReg u.RIP.toNat) (by simp)
  have checks : ∀ row ∈ headCallers, ∀ p ∈ headPointerPairs,
      rspIn row.call = (row.rsp, row.rsp) ∧ row.address + 0x18 ≤ 2^64 ∧
      argumentDispPointer p.2 (headResultReg p.2) (row.call, row.call + 5) row.offset 0x18 = true := by decide +kernel
  obtain ⟨rsp, room, checked⟩ := checks _ listed _ pair
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_, interval⟩ := Sub.Pid1Stack.frame_source inv (fun split => (src.past split).1.2.pid1Frames.2.1) member
  rw [← pc, rsp] at interval
  have exactRSP : (f.edge.before.regValue .rsp).toNat = r.rsp := Nat.le_antisymm interval.2 interval.1
  let e : Edge := ⟨s, .run i, u, es⟩
  have same : callStack (h ++ [e]) = callStack h := by
    rw [callStack_snoc, stackChange_of_keepPC (e := e) stays]; rfl
  have origin : (⟨.argument 0 r.call .rsp, r.offset⟩ : Slot).At (h ++ [e]) r.address := by
    refine ⟨r.rsp, ⟨f, ?_, pc.symm, exactRSP.symm⟩, by simp [HeadCaller.address]⟩
    rw [same, head]
    rfl
  have dest : (u.regValue (headResultReg u.RIP.toNat)).toNat = r.address := by
    rw [keep, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact argumentDispLanding checked reached dest room origin
    (callerGuard_after inv src first pc.symm ret stays step)

end ProvableZdr.Gate.Proof.Pid1Prov
