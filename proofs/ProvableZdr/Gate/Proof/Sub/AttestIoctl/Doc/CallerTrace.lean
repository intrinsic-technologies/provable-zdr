import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerRows
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload
import ProvableZdr.Gate.Contracts.Receive.AttestVisibleSpan

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup CryptoBridge Sub.Kept

/-- A measured user instruction and the passive decisions up to the next instruction. -/
def Insn (pc : BitVec 64) (s t : KernelState) : Prop :=
  ∃ h w i u es, Invariant installed h s w ∧ Control.selected s ∧ s.RIP = pc ∧
    Engine.step P s (.run i) = .next u es ∧ SameProcessView u t

inductive Trace : List (BitVec 64) → KernelState → KernelState → Prop where
  | nil (s) : Trace [] s s
  | cons {pc pcs s u t} : Insn pc s u → Trace pcs u t → Trace (pc :: pcs) s t

theorem view_trans {s u t : KernelState} (a : SameProcessView s u) (b : SameProcessView u t) :
    SameProcessView s t := by
  refine ⟨?_, b.current.trans a.current, b.tasks.trans a.tasks, b.processes.trans a.processes,
    b.spaces.trans a.spaces, b.backing.trans a.backing⟩
  calc
    t = {u with external := t.external} := b.cpu
    _ = {s with external := t.external} := congrArg (fun x : KernelState => {x with external := t.external}) a.cpu

def Regular (pcs : List (BitVec 64)) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP ∈ pcs →
    Engine.step P s (.run i) = .next u es → KernelTables s u

theorem filter_run {s u i es} (sel : Control.selected s) :
    parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
  simp [parentInstruction, sel.1, sel.2]

theorem filter_other {e : Edge} (other : ∀ i, e.decision ≠ .run i) : parentInstruction e = none := by
  rcases e with ⟨s, d, u, es⟩
  cases d <;> first | rfl | exact (other _ rfl).elim

/-- Remove passive decisions while keeping both endpoints of every instruction. -/
private theorem compress {pcs : List (BitVec 64)} (regular : Regular pcs)
    (keeps : ∀ pc ∈ pcs, gateKeepsFrames pc.toNat = true)
    {rows : List Edge} {s t : KernelState} (path : DispatcherPath s rows t)
    {h w} (inv : Invariant installed (h ++ rows) t w) (solo : Solo pid1 s)
    (within : ∀ pc ∈ rows.filterMap parentInstruction, pc ∈ pcs) :
    (∃ start, SameProcessView s start ∧ Trace (rows.filterMap parentInstruction) start t) ∧
    (∀ y ∈ rows, Control.selected y.before) ∧ callStack (h ++ rows) = callStack h := by
  induction path generalizing h with
  | nil => exact ⟨⟨_, SameProcessView.refl _, .nil _⟩, by simp, by simp⟩
  | @cons s d u es rest t step _ path ih =>
    let e : Edge := ⟨s, d, u, es⟩
    obtain ⟨c, prior⟩ := Sub.Kept.inv_split inv (pre := h) (x := e) (tail := rest) rfl
    have tail : Invariant installed ((h ++ [e]) ++ rest) t w := by simpa [e] using inv
    have sub : ∀ p ∈ rest.filterMap parentInstruction, p ∈ pcs := fun p m =>
      within p (List.mem_filterMap.mpr (by
        obtain ⟨y, inside, eq⟩ := List.mem_filterMap.mp m
        exact ⟨y, List.mem_cons_of_mem _ inside, eq⟩))
    have sel := Receive.selected_of_solo solo
    have more (next : Solo pid1 u) (keep : stackChange e = .keep) :
        (∃ start, SameProcessView u start ∧ Trace (rest.filterMap parentInstruction) start t) ∧
        (∀ y ∈ e :: rest, Control.selected y.before) ∧ callStack (h ++ e :: rest) = callStack h := by
      obtain ⟨trace, all, stack⟩ := ih tail next sub
      refine ⟨trace, ?_, ?_⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl | inside
        · exact sel
        · exact all y inside
      · simpa [List.append_assoc, callStack_snoc, keep, adjustStack] using stack
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      have atPC : parentInstruction e = some s.RIP := filter_run sel
      have hit := within s.RIP (List.mem_filterMap.mpr ⟨e, List.mem_cons_self, atPC⟩)
      obtain ⟨⟨p, view, tr⟩, all, stack⟩ :=
        more (solo.of_tables (regular prior sel hit step)) (stackChange_of_keepPC (keeps _ hit))
      refine ⟨⟨s, SameProcessView.refl _, ?_⟩, all, stack⟩
      change Trace ((e :: rest).filterMap parentInstruction) s t
      rw [List.filterMap_cons, atPC]
      exact .cons ⟨h, c, i, u, es, prior, sel, rfl, step, view⟩ tr
    · have other : ∀ i, e.decision ≠ .run i := fun i eq => ran ⟨i,eq⟩
      obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq _ => other i eq) step
      · obtain ⟨⟨p, link, tr⟩, all, stack⟩ :=
          more (view.solo solo) (stackChange_of_nonrun other)
        refine ⟨⟨p, view_trans view link, ?_⟩, all, stack⟩
        change Trace ((e :: rest).filterMap parentInstruction) p t
        rwa [List.filterMap_cons, filter_other other]
      · exact bad.elim

/-- A path whose interior PCs have a single measured predecessor. -/
def straight (first : BitVec 64) (rest : List (BitVec 64)) (last : BitVec 64) : InstructionPath :=
  ⟨fun j => (first :: rest ++ [last]).getD j 0, rest.length + 1⟩

theorem history {first last : BitVec 64} {rest : List (BitVec 64)}
    (clear : ProtectedInterior (straight first rest last))
    (single : ∀ j : Fin (rest.length + 1),
      ((straight first rest last).pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j : Fin (rest.length + 1), (straight first rest last).pc (j.val+1) ≠ 0x400000)
    (sites : (List.range (rest.length + 1)).map (straight first rest last).pc = first :: rest)
    (finish : (straight first rest last).pc (rest.length + 1) = last)
    (outside : ¬ChildWindow first.toNat) (regular : Regular (first :: rest))
    (keeps : ∀ pc ∈ first :: rest, gateKeepsFrames pc.toNat = true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = last) :
    ∃ pre more t v, h = pre ++ more ∧ Invariant installed pre t v ∧ Control.selected t ∧
      t.RIP = first ∧ callStack h = callStack pre ∧ Trace (first :: rest) t s ∧
      ∀ y ∈ more, Sub.SealSite.QuietEdge y := by
  have safe : NoExceptionalIncoming (straight first rest last) := NoExceptionalIncoming.of_transfers clear single Coverage.gateTransferCoverage_local
  obtain ⟨past, rows, split, record, _⟩ := safe.visible_history inv (fun j hj => away ⟨j,hj⟩)
    (k := rest.length + 1) (Nat.le_refl _) ⟨_, Control.activeContext sel.1 sel.2, pc.trans finish.symm⟩
  rw [sites] at record
  obtain ⟨idle, e, tail, eq, _, atFirst, later⟩ := List.filterMap_eq_cons_iff.mp record
  let pre := past ++ idle
  have cut : h = pre ++ e :: tail := by simp [pre, split, eq]
  obtain ⟨v, prior⟩ := Sub.Kept.inv_split inv cut
  have dst : Invariant installed (pre ++ e :: tail) s w := cut ▸ inv
  obtain ⟨st, path⟩ := last_segment (e := e) dst.reached
  obtain ⟨i, dec, active, ip⟩ := parentInstruction_source atFirst
  have run : Engine.step P e.before (.run i) = .next e.after e.events := dec ▸ st
  have hit : e.before.RIP ∈ first :: rest := ip ▸ List.mem_cons_self
  have alone := dispatcher_solo prior.endpoint active (ip ▸ outside)
  have invEnd : Invariant installed ((pre ++ [e]) ++ tail) s w := by simpa using dst
  obtain ⟨⟨next, link, walk⟩, all, stk⟩ := compress regular keeps path invEnd
    (alone.of_tables (regular prior active hit run)) (fun p m => List.mem_cons_of_mem _ (later ▸ m))
  rw [later] at walk
  have stack : callStack h = callStack pre := by
    calc
      callStack h = callStack ((pre ++ [e]) ++ tail) := by simp [cut]
      _ = callStack (pre ++ [e]) := stk
      _ = callStack pre := by rw [callStack_snoc, stackChange_of_keepPC (keeps _ hit)]; rfl
  refine ⟨pre, e :: tail, e.before, v, cut, prior, active, ip, stack,
    .cons ⟨_, _, _, _, _, prior, active, ip, run, link⟩ walk, ?_⟩
  intro y m
  rcases List.mem_cons.mp m with rfl | inside
  · exact quiet_of_selected active
  · exact quiet_of_selected (all y inside)

theorem seg_append {site rets h more F} (seg : SegFrom site rets h F)
    (quiet : ∀ y ∈ more, Sub.SealSite.QuietEdge y) : SegFrom site rets (h ++ more) F := by
  obtain ⟨pre, e, v, tail, i, cut, prior, dec, active, pc, chain, before, f⟩ := seg
  refine ⟨pre, e, v, tail ++ more, i, by simp [cut], prior, dec, active, pc, chain, ?_, f⟩
  exact List.forall_mem_append.mpr ⟨before, quiet⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
