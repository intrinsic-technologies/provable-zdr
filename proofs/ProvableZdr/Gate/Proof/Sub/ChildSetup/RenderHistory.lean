import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderLoads
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RequestAtFormat
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Contracts.Launch.ParentSilent

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CryptoBridge CallSetup Census Sub.Kept

private def formatter : Row where
  anchors := [Span.at 0x402c68]
  live := [⟨0x402c6f,0x402d1b,[]⟩,⟨0x4032c7,0x40335d,[]⟩]

set_option maxRecDepth 65536 in
private theorem formatter_closed : formatter.closed = true := by decide +kernel

/-- The history segment starts at the actual first length load. Every subsequent observed
PID-1 context before the final increment stays inside the two formatter regions. -/
private theorem formatterOrigin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40335d) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP = 0x402c68 ∧
      ∀ mid x tail, rest = mid ++ x :: tail → ∀ ctx, Here x.before ctx →
        ReleasePC.reached ctx.RIP.toNat = true →
        ∃ p ∈ formatter.live ++ formatter.anchors, onSpan (pre ++ e :: mid) ctx p := by
  have on : ∃ p ∈ formatter.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x4032c7,0x40335d,[]⟩, by decide, ?_, ?_, List.nil_prefix⟩ <;> change _ ≤ _ <;>
      simp [ThreadContext.capture, pc] <;> decide
  obtain ⟨pre, e, v, rest, j, split, old, _, active, anchor, _, _, stay, _⟩ :=
    formatter.holds_regs_src formatter_closed (fun _ no => by cases no) rfl (fun _ no => by cases no)
      inv src _ (here_capture sel) on
  rcases anchor with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨pre,e,rest,v,split,old,src_prefix src split,active,BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo),stay⟩
  · cases bad

/-- Actual PID-1 formatter instructions, with only unchanged process views between them. -/
inductive FormatterPath : KernelState → KernelState → Prop where
  | nil {s} : FormatterPath s s
  | run {s u t h w i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
      (sel : Control.selected s) (stage : Launch.FormatStage h s)
      (step : Engine.step P s (.run i) = .next u es) (tail : FormatterPath u t) : FormatterPath s t
  | quiet {s u t} (view : Launch.PrepQuietView s u) (tail : FormatterPath u t) : FormatterPath s t

private def exits : List (BitVec 64) := [0x405df7,0x405e01,0x403370]

private theorem walk {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    {pre s tail} (path : DispatcherPath s tail t) (split : h = pre ++ tail)
    (stage : Launch.FormatStage pre s) (endPC : t.RIP ∉ exits)
    (inside : ∀ e ∈ tail, Control.selected e.before → e.before.RIP ∉ exits) :
    FormatterPath s t ∧ (monAt installed h).active = (monAt installed pre).active := by
  induction path generalizing pre with
  | nil => exact ⟨.nil, by simp [split]⟩
  | @cons s d u es tail t step _ path ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have cut : h = pre ++ e :: tail := split
    have source := src_prefix src cut
    obtain ⟨w0, inv0'⟩ := inv.prefix pre.length e (by simp [cut])
    have inv0 : Invariant installed pre s w0 := by simpa only [cut, List.take_left] using inv0'
    obtain ⟨w1, inv1⟩ := PhaseSrc.after_inv inv cut
    have solo : Solo pid1 s := by cases stage with | f1 st => exact st.solo | f2 st => exact st.solo
    have sel := Launch.selected_of_solo_prep solo
    have notExit (su : Control.selected u) : u.RIP ∉ exits := by
      cases path with
      | nil => exact endPC
      | cons => exact inside _ (List.mem_cons_of_mem _ List.mem_cons_self) su
    have next : Launch.FormatStage (pre ++ [e]) u := by
      rcases Launch.formatStage_step inv0 source.machine inv1 stage step with ok | ⟨_,su,err⟩ | ⟨su,_,rip,_⟩
      · exact ok
      · apply False.elim (notExit su _)
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at err
        rcases err with p | p <;> rw [p] <;> decide
      · exact False.elim (notExit (Launch.selected_of_solo_prep su) (by rw [rip]; decide))
    have split' : h = (pre ++ [e]) ++ tail := by simpa only [List.append_assoc, List.singleton_append] using cut
    obtain ⟨further, same⟩ := ih inv src split' next endPC
      (fun x m => inside x (List.mem_cons_of_mem _ m))
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := run
      have mon := congrArg Monitor.active
        (Launch.pid1_run_noEmission (h := pre) source.machine solo.current step).2.2.2.2
      exact ⟨.run inv0 source sel stage step further, same.trans mon⟩
    · obtain ⟨qv,nc,_⟩ := Launch.nonrun_solo_silent_prep source.machine solo (fun i eq => run ⟨i,eq⟩) step
      have mon := congrArg Monitor.active
        (Launch.monAt_snoc_silent nc (nsm_silent (e := e) qv.nsm) inv1.endpoint.monitor)
      exact ⟨.quiet qv further, same.trans mon⟩

/-- At the final increment the input comes from the first measured length load of the same
active attempt. The request witness can be taken at any later cut that is still active. -/
theorem authenticatedFormatterPath {h s w suffix t v i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40335d) (active : (monAt installed h).active = some i)
    (later : Invariant installed (h ++ suffix) t v)
    (stillActive : (monAt installed (h ++ suffix)).active = some i)
    (request : ChildFds.ForkRequest (h ++ suffix) i req weights)
    (entryFact : type_of% @reqAtFormatEntry := by exact @reqAtFormatEntry) :
    ∃ first, first.RIP = 0x402c68 ∧ RequestBytes first req ∧ FormatterPath first s := by
  obtain ⟨pre, e, rest, w0, cut, old, source, selected, entry, stay⟩ := formatterOrigin inv src sel pc
  obtain ⟨step, path⟩ := last_segment (cut ▸ inv.reached)
  have fullPath : DispatcherPath e.before (e :: rest) s := by
    cases e; exact .cons step (fun _ => trivial) path
  have inside : ∀ x ∈ e :: rest, Control.selected x.before → x.before.RIP ∉ exits := by
    intro x mem on out
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [entry] at out; exact (by decide : (0x402c68 : BitVec 64) ∉ exits) out
    obtain ⟨mid, tail, split⟩ := List.append_of_mem mem
    have measured : ReleasePC.reached x.before.RIP.toNat = true := by
      simp only [exits, List.mem_cons, List.mem_nil_iff, or_false] at out
      rcases out with p | p | p <;> rw [p] <;> decide +kernel
    obtain ⟨p, hit, lo, hi, _⟩ := stay mid x tail split _ (here_capture on) measured
    have outside : ∀ p ∈ formatter.live ++ formatter.anchors, ∀ n ∈ [0x405df7,0x405e01,0x403370],
        ¬ (p.lo ≤ n ∧ n ≤ p.hi) := by decide +kernel
    have n : x.before.RIP.toNat ∈ [0x405df7,0x405e01,0x403370] := by
      simp only [exits, List.mem_cons, List.mem_nil_iff, or_false] at out
      rcases out with p | p | p <;> rw [p] <;> decide
    exact outside _ hit _ n ⟨lo,hi⟩
  obtain ⟨trace, agree⟩ := walk inv src fullPath cut
    (.f1 (firstFormatStage old source selected (by rw [entry]; decide))) (by rw [pc]; decide) inside
  have join : h ++ suffix = pre ++ ((e :: rest) ++ suffix) := by simp [cut]
  exact ⟨_,entry,.of_bytesAt (entryFact old source selected entry (agree ▸ active)
    (join ▸ later) (join ▸ stillActive) (join ▸ request)),trace⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
