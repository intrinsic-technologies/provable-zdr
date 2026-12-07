import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAt
import ProvableZdr.Gate.Proof.WriteCensus.All
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Chain
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.JointHistory
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.ArmInputs

/-! # The model file at the record point: one edge

The tools of the tail walks, none of which mentions a particular arm:

* `strongAlong`: induction along the history with the invariant at both ends of each edge and the
  statement at every earlier reached state;
* `sourceFacts_of_held`: the source facts at every invariant state from the carried facts at every
  invariant state (the global premises of the old statements, which are wrappers of the
  source-local ones);
* `into_gen`: a selected PID-1 instruction that lands on one of `tgts` starts at one of `srcs` or
  returns to the continuation of the top call frame;
* `BackSpec`: a selected PID-1 instruction changes only bytes of PID 1's memory;
* `ready_run`, `carried_run`: the model file across such an instruction that keeps the bytes of
  the descriptor at `0x5510dc`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-! ### Induction along the history -/

/-- Induction along the history. Each edge supplies the invariant at its source and at its
target, and the statement at every reached state whose history is no longer than the source's. -/
theorem strongAlong {A : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → A [] s)
    (step : ∀ {h s w d u es v}, Invariant installed h s w →
      Invariant installed (h ++ [⟨s, d, u, es⟩]) u v → Engine.step P s d = .next u es →
      (∀ {h' s' w'}, Invariant installed h' s' w' → h'.length ≤ h.length → A h' s') →
      A (h ++ [⟨s, d, u, es⟩]) u)
    {h s w} (inv : Invariant installed h s w) : A h s := by
  suffices all : ∀ n, ∀ {h s w}, Invariant installed h s w → h.length ≤ n → A h s from
    all _ inv (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro h s w inv small
    have reach := inv.reached
    cases reach with
    | boot ok loaded => exact boot ok loaded
    | snoc _ _ => simp at small
  | succ n ih =>
    intro h s w inv small
    have reach := inv.reached
    cases reach with
    | boot ok loaded => exact boot ok loaded
    | @snoc pre state d _ es _ accepted =>
      obtain ⟨prior, snapshot⟩ := inv.prefix pre.length ⟨state, d, s, es⟩ (by simp)
      have source : Invariant installed pre state prior := by simpa using snapshot
      refine step source inv accepted fun inv' le => ih inv' ?_
      simp only [List.length_append, List.length_cons, List.length_nil] at small
      omega

/-- The state reached by a nonempty history is its last edge's target. -/
theorem state_of_snoc {pre : List Edge} {e : Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed (pre ++ [e]) s w) : s = e.after := by
  have reach := inv.reached
  generalize eq : pre ++ [e] = g at reach
  cases reach with
  | boot _ _ => simp at eq
  | snoc _ _ =>
    obtain ⟨_, last⟩ := List.append_inj' eq rfl
    cases last
    rfl

/-- The source facts at every invariant state, from `MachineInv` and the extra invariant at every
invariant state. The old global statements of the tail walks are wrappers of the source-local ones
through this. -/
theorem sourceFacts_of_held (machine : Receive.ReachedMachineInv) (extra : ExtraHeld) {h s w}
    (inv : Invariant installed h s w) : SourceFacts h s := by
  refine ⟨machine inv, extra inv, fun {pre x tail} split => ?_⟩
  obtain ⟨c, invX⟩ := inv.prefix pre.length x (by simp [split])
  have takeX : h.take pre.length = pre := by simp [split]
  rw [takeX] at invX
  have next : ∃ v, Invariant installed (pre ++ [x]) x.after v := by
    cases tail with
    | nil =>
      subst split
      exact ⟨w, (state_of_snoc inv) ▸ inv⟩
    | cons y ys =>
      obtain ⟨c', invY⟩ := inv.prefix (pre.length + 1) y (by simp [split])
      have takeY : h.take (pre.length + 1) = pre ++ [x] := by
        rw [split]
        simp [List.take_append, List.take_of_length_le (Nat.le_succ pre.length)]
      rw [takeY] at invY
      exact ⟨c', (state_of_snoc invY) ▸ invY⟩
  obtain ⟨v, invNext⟩ := next
  exact ⟨⟨machine invX, extra invX⟩, fun _ _ => ⟨machine invNext, extra invNext⟩⟩

/-- The source facts at the state an edge leaves, from those at the state it reaches. -/
theorem src_snoc {h s d u es} (src : SourceFacts (h ++ [⟨s, d, u, es⟩]) u) : SourceFacts h s :=
  Sub.Pid1FdSources.src_at src (pre := h) (x := ⟨s, d, u, es⟩) (tail := []) rfl

/-- The source facts at an earlier nonempty prefix of a history with source facts, at that prefix's
own reached state. -/
theorem src_of_prefix {h0 s0 w0 h s w rest} (inv0 : Invariant installed h0 s0 w0)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (split : h = h0 ++ rest)
    (nonempty : h0 ≠ []) : SourceFacts h0 s0 := by
  obtain ⟨pre, e, h0eq⟩ := (List.eq_nil_or_concat h0).resolve_left nonempty
  try simp only [List.concat_eq_append] at h0eq
  subst h0eq
  have s0eq : s0 = e.after := state_of_snoc inv0
  cases rest with
  | nil =>
    simp only [List.append_nil] at split
    subst split
    have seq : s = e.after := state_of_snoc inv
    rw [s0eq, ← seq]
    exact src
  | cons x tail =>
    have srcX : SourceFacts (pre ++ [e]) x.before :=
      Sub.Pid1FdSources.src_at src (pre := pre ++ [e]) (x := x) (tail := tail) split
    obtain ⟨c, invX⟩ := inv.prefix (pre.length + 1) x (by simp [split])
    have take : h.take (pre.length + 1) = pre ++ [e] := by
      rw [split]
      simp [List.take_append, List.take_of_length_le (Nat.le_succ pre.length)]
    rw [take] at invX
    have xeq : x.before = e.after := state_of_snoc invX
    rw [s0eq, ← xeq]
    exact srcX

/-- Induction along the history with the source facts: as `strongAlong`, with the source facts at
both ends of each edge and the statement only at earlier states with source facts. -/
theorem srcAlong {A : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → A [] s)
    (step : ∀ {h s w d u es v}, Invariant installed h s w → SourceFacts h s →
      Invariant installed (h ++ [⟨s, d, u, es⟩]) u v → SourceFacts (h ++ [⟨s, d, u, es⟩]) u →
      Engine.step P s d = .next u es →
      (∀ {h' s' w'}, Invariant installed h' s' w' → SourceFacts h' s' → h'.length ≤ h.length →
        A h' s') →
      A (h ++ [⟨s, d, u, es⟩]) u)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : A h s :=
  strongAlong (A := fun h s => SourceFacts h s → A h s) (fun ok loaded _ => boot ok loaded)
    (fun invS invU st ih src => step invS (src_snoc src) invU src st
      (fun inv' src' le => ih inv' le src')) inv src

/-! ### Inputs at a state with source facts -/

/-- `SendArmsState` at a state with source facts. -/
def SendArmsStateSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    (s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f ∨ s.RIP = 0x400fa9 ∨ s.RIP = 0x400b56) →
    Control.gateByte s 0x5510e0 ≠ some 2

/-- `RequestFailState` at a state with source facts. -/
def RequestFailStateSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    (s.RIP = 0x40100a ∨ s.RIP = 0x40102b ∨ s.RIP = 0x40105a) →
    Control.gateByte s 0x5510e0 = some 3

/-! ### Arrivals -/

private def switchAll (j : GateJumpTable) (ok : Nat → Bool) : Bool :=
  (List.range j.count).all fun k => ok (rodataTarget (j.offset + 8 * k)).toNat

/-- A row that is not one of `srcs` has no successor among `tgts` (RET rows aside). -/
def intoOk (srcs tgts : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if srcs.contains pc then true
  else
    match p.2 with
    | .sys => true
    | .ord _ np =>
      match np with
      | .fall nxt => !tgts.contains nxt.toNat
      | .branch tgt none => !tgts.contains tgt.toNat
      | .branch tgt (some fl) => !tgts.contains tgt.toNat && !tgts.contains fl.toNat
      | .callDirect tgt => !tgts.contains tgt.toNat
      | .callIndirect tgt => !tgts.contains tgt.toNat
      | .rep fl => !tgts.contains pc && !tgts.contains fl.toNat
      | .switch j => switchAll j fun t => !tgts.contains t
      | .ret => true

/-- A selected PID-1 instruction that lands, selected, on one of `tgts` starts at one of `srcs`,
or it is a return to the continuation of the top call frame. -/
theorem into_gen_src (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨ ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation := by
  refine lands_from_or_returns srcs tgts sweep reached inv active step
    (src.extra.stack.toSS.switch.bound active) ?_ selU target
  rintro ⟨lo, hi, opcode⟩
  obtain ⟨f, tail, head, slot⟩ := retAlignedAt_of_src src inv active lo hi opcode
  have saved := liveFramesAt_of_src src inv f (by rw [head]; exact List.mem_cons_self)
  exact ⟨f, tail, head, saved.stackTop_eq active slot⟩

/-- No CALL row has its continuation among `tgts`. -/
def noContOk (tgts : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => !tgts.contains (p.1.toNat + n)
  | _ => true

/-- With no CALL continuation among `tgts`, a selected PID-1 instruction that lands, selected, on
one of them starts at one of `srcs`. -/
theorem into_plain_src (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (noContOk tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) : s.RIP.toNat ∈ srcs := by
  rcases into_gen_src srcs tgts sweep reached inv src active step selU target with
    from_ | ⟨f, tail, head, top⟩
  · exact from_
  · have live : f ∈ callStack h := head ▸ List.mem_cons_self
    obtain ⟨rowOk, _⟩ := Sub.Pid1Stack.frame_callTop inv live
    obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
    obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
    have value := Sub.Pid1Stack.cont_toNat rowOk hiPC
    obtain ⟨np', rowMem⟩ := Sub.Pid1Stack.frame_row inv live
    have ok := List.all_eq_true.mp calls _ rowMem
    have landed : tgts.contains (f.edge.before.RIP.toNat + f.length) = true := by
      apply List.contains_iff_mem.mpr
      have eq : u.RIP.toNat = f.edge.before.RIP.toNat + f.length := by
        rw [top]; exact value
      rw [← eq]; exact target
    have ok' : (!tgts.contains (f.edge.before.RIP.toNat + f.length)) = true := ok
    rw [landed] at ok'
    cases ok'

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
