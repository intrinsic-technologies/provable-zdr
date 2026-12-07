import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderWriteActive
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedFields

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

private theorem onlyWrite {r : Row} {p : Span}
    (sys : ∀ row ∈ Coverage.syscallRows, p.lo ≤ row.1 → row.1 ≤ p.hi → row.2 = 1)
    (crypto : PhaseSrc.noCrypto p = true) : CallMisses r p := by
  have disjoint {h s task entry} (parts : Parts h s) (found : s.external.task? pid1 = some task)
      (carry : Coverage.Carries task.phase entry) (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context) := by
    have nr : (Engine.syscallNumber entry.context).toNat = 1 :=
      sys _ (PhaseSrc.saved_row parts.machine found carry) on.1 on.2.1
    simp [AvoidRel.SyscallWriteDisjoint, nr]
  exact {
    pending := fun _ parts c on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
      exact disjoint parts found (.inl phase) on
    blocked := fun _ parts task entry wait found phase on =>
      (parts.stop.pid1WaitArgs found phase).writeDisjoint
        (disjoint parts found (.inr (.inl ⟨wait, phase⟩)) on)
    crypto := fun _ _ call on => (PhaseSrc.crypto_off crypto call on).elim }

set_option maxRecDepth 65536 in
private theorem writeChain {h s w f} (inv : Invariant installed h s w)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e) :
    [0x403379] <+: callSites h := by
  obtain ⟨tail, stack⟩ := List.head?_eq_some_iff.mp head
  have member : f ∈ callStack h := stack ▸ List.mem_cons_self
  obtain ⟨t, _, flow⟩ := frame_flow inv member
  obtain ⟨_, _, _, addr⟩ := frame_fn inv member
  rw [cont] at addr
  have returns : successors.all (fun row => match row.2 with
    | .call _ ret => ret != 0x40337e || row.1 == 0x403379
    | _ => true) = true := by decide +kernel
  have site := List.all_eq_true.mp returns _ flow
  simp only [← addr] at site
  have pc : f.edge.before.RIP.toNat = 0x403379 := beq_iff_eq.mp site
  rw [callSites, stack, List.map_cons, pc]
  exact List.prefix_append _ _

private def writeCount : Row where
  anchors := [Span.at 0x40335d, Span.at 0x403382, Span.at 0x40339a]
  live := [⟨0x403360, 0x403379, []⟩, ⟨0x400160, 0x40016e, [0x403379]⟩]
  regs := [.r13]
  bytes := [(0x447bb0, 0x447fae)]

set_option maxRecDepth 65536 in
private theorem writeCountClosed : writeCount.closed = true := by decide +kernel

/-- The pending count is one past the final LF index. All output bytes still match the state
at the increment immediately following that LF store. -/
theorem renderedWriteAttemptOrigin {h s w f input fd count}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧ e.before.RIP = 0x40335d ∧
      (monAt installed h).active = (monAt installed pre).active ∧
      count.toNat = (e.before.regValue .r13).toNat + 1 ∧
      ∀ k < 0x3fe, Control.gateByte s (0x447bb0 + k) = Control.gateByte e.before (0x447bb0 + k) := by
  obtain ⟨c, _, _, _, _, _, rip, _, _, _, r13, _⟩ := write.call
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
  have ctx : Here s (Pid1Prov.savedIssueContext c.entry) := .inr ⟨c.task, c.entry, found, .inl phase, rfl⟩
  have issue : (Pid1Prov.savedIssueContext c.entry).RIP.toNat = 0x40016e := by
    change (BitVec.sub c.entry.returnPoint.rip 2).toNat = _
    rw [rip]; decide
  have on : ∃ p ∈ writeCount.live, onSpan h (Pid1Prov.savedIssueContext c.entry) p :=
    ⟨⟨0x400160,0x40016e,[0x403379]⟩, by decide, by change 0x400160 ≤ _; rw [issue]; decide,
      by change _ ≤ 0x40016e; rw [issue]; decide, writeChain inv head cont⟩
  obtain ⟨pre, e, v, tail, j, split, old, dec, sel, anch, regs, bytes, stay, _⟩ :=
    writeCount.holds_src writeCountClosed (fun _ no => by cases no) (fun p mem => onlyWrite
      ((by decide +kernel : ∀ p ∈ writeCount.live, ∀ row ∈ Coverage.syscallRows,
        p.lo ≤ row.1 → row.1 ≤ p.hi → row.2 = 1) p mem)
      ((by decide +kernel : ∀ p ∈ writeCount.live, PhaseSrc.noCrypto p = true) p mem))
      (fun _ no => by cases no) inv src _ ctx on
  have run := PhaseSrc.anchor_step inv split dec
  have source := src_prefix src split
  have at_ : e.before.RIP = 0x40335d := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
    · simp only [writeCount, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      all_goals
        have retry : e.before.RIP = 0x403382 ∨ e.before.RIP = 0x40339a := by
          first | exact .inl (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
                | exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
        obtain ⟨next, dest⟩ := writeRetryFallsThrough old source sel run retry
        have reached : ReleasePC.reached e.after.RIP.toNat = true := by rcases dest with q | q <;> rw [q] <;> decide +kernel
        obtain ⟨_, pos, m, lo', hi', _⟩ := after_anchor_on (r := writeCount) inv ctx on split stay next reached
        have miss : ∀ p ∈ writeCount.live ++ writeCount.anchors, ∀ q ∈ [0x403384,0x40339c],
            ¬ (p.lo ≤ q ∧ q ≤ p.hi) := by decide +kernel
        have inside : e.after.RIP.toNat ∈ [0x403384,0x40339c] := by
          rcases dest with q | q <;> rw [q] <;> decide
        exact (miss _ m _ inside ⟨lo',hi'⟩).elim
    · cases bad
  have endpoint : BeforeWriteReply s := by
    intro ctx' here
    rw [Here.unique here ctx, issue]; decide
  have onPath : ∀ x ∈ e :: tail, BeforeWriteReply x.before := by
    intro x mem ctx' here
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [Here.unique here (here_capture sel)]
      change x.before.RIP.toNat ∉ writeExits
      rw [at_]; decide
    obtain ⟨mid,post,split'⟩ := List.append_of_mem mem
    intro outside
    have measured : ReleasePC.reached ctx'.RIP.toNat = true :=
      (by decide +kernel : ∀ pc ∈ writeExits, ReleasePC.reached pc = true) _ outside
    obtain ⟨p,hit,lo,hi,_⟩ := stay mid x post split' ctx' here measured
    exact (by decide +kernel : ∀ p ∈ writeCount.live ++ writeCount.anchors, ∀ pc ∈ writeExits,
      ¬ (p.lo ≤ pc ∧ pc ≤ p.hi)) _ hit _ outside ⟨lo,hi⟩
  obtain ⟨step, tailPath⟩ := last_segment (split ▸ inv.reached)
  have path : DispatcherPath e.before (e :: tail) s := by
    cases e; exact .cons step (fun _ => trivial) tailPath
  have active := activeThroughWrite inv src path split
    (.format (.f2 (secondFormatStage old source sel (by rw [at_]; decide)))) endpoint onPath
  obtain ⟨eff,ext⟩ := WriteCensus.fastStepExactBacking F4011a0P08.row40335d old.endpoint.refined.machine sel at_ run
  have inc : e.after.regValue .r13 = e.before.regValue .r13 + 1 := eff.writes
  have unchanged : e.after.external = e.before.external := ext
  have atCount : c.entry.context.get .r13 = e.after.regValue .r13 := regs .r13 (by decide)
  have bound := (secondFormatStage old source sel (by rw [at_]; decide)).hr13Lt (by rw [at_]; decide)
  refine ⟨pre, e, tail, v, split, old, source, sel, at_, active, ?_, ?_⟩
  · rw [← r13, atCount, inc, BitVec.toNat_add]
    change (_ + 1) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  · intro k bound
    have kept := bytes _ (show writeCount.Q (0x447bb0 + k) from
      ⟨(0x447bb0,0x447fae), by decide, by dsimp; omega, by dsimp; omega⟩)
    simpa only [Control.gateByte, unchanged] using kept

end ProvableZdr.Gate.Proof.Sub.ChildSetup
