import ProvableZdr.Gate.Proof.Machine.Cut.PauseArrival
import ProvableZdr.Gate.Proof.Machine.Cut.Visible
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames

/-! # Where a PID-1 instruction can enter a cut PC

`cut_route`: if a selected PID-1 instruction leaves PID 1 selected at a cut PC (`CutPc`), the
instruction ran at one of the thirteen measured predecessors `cutSources`. The argument is
`pause_arrival`'s over the eleven cut PCs:

* a gate instruction has an exact census row (`Census.All.stepSpec_of_reached`); a kernel-checked
  scan of `allEntries` (`rows_avoid_cut`) finds no other row with a static successor at a cut PC,
  and no jump table targets one;
* a RET returns to the continuation of a live CALL frame (`aligned`), and no measured CALL returns
  to a cut PC (`calls_avoid_cut`);
* a live crypto call stays outside the gate text or returns to the continuation of its own live
  CALL frame (`LiveCryptoDF.liveCrypto_step_core`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- The eleven cut PCs (`CutPc`). -/
def cutPCs : List Nat := [0x400b5d, 0x400eca, 0x403af3, 0x40659f, 0x400d8b, 0x400e66, 0x400f7d,
  0x40107b, 0x40116a, 0x4000a9, 0x4003b0]

/-- The instructions from which PID 1 enters a cut PC. -/
def cutSources : List Nat := [0x400b56, 0x401146, 0x400ec8, 0x403aec, 0x40659c, 0x400d88, 0x400e5f,
  0x400f76, 0x401074, 0x401163, 0x4000a7, 0x4000b0, 0x400fdc]

theorem cutPc_mem {rip : BitVec 64} (cut : CutPc rip = true) : rip.toNat ∈ cutPCs := by
  simp only [CutPc, ReleasePC.readFrame, ReleasePC.launchCall, ReleasePC.replySeal,
    ReleasePC.replyAES, ReleasePC.frameWrites, ReleasePC.pause, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at cut
  simp only [cutPCs, List.mem_cons, List.not_mem_nil, or_false]
  rcases cut with ((((r | r) | r) | r) | r)
  · subst r; decide
  · omega
  · omega
  · omega
  · subst r; decide

namespace RestRoute
open PauseArrival

def rowAvoidsCut (p : BitVec 64 × StepKind) : Bool :=
  (PauseArrival.rowTargets p.1 p.2).all (fun t => !(cutPCs.contains t.toNat) || cutSources.contains p.1.toNat)

set_option maxRecDepth 8192 in
theorem rows_avoid_cut : All.allEntries.all rowAvoidsCut = true := by decide +kernel

theorem indirect_avoid_cut : ∀ pc ∈ cutPCs, pc ∉ CallSetup.indirectTargets := by decide +kernel

def callAvoidsCut (row : GateCallSite) : Bool :=
  !(cutPCs.contains (BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length)).toNat)

set_option maxRecDepth 8192 in
theorem calls_avoid_cut : gateCallSites.all callAvoidsCut = true := by decide +kernel

/-- No live CALL frame returns to a cut PC. -/
theorem frame_avoids_cut {h f} (member : f ∈ callStack h) : f.continuation.toNat ∉ cutPCs := by
  intro mem
  obtain ⟨_, _, _, _, _, size⟩ := callStack_origin member
  obtain ⟨row, listed, pc, len⟩ := gateCallSite_of_length size
  have yes := List.all_eq_true.mp calls_avoid_cut row listed
  have eq : f.continuation = BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length) := by
    simp only [CallFrame.continuation, pc, ← len]
  have hit : cutPCs.contains (BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length)).toNat = true := by
    rw [← eq]; exact List.elem_eq_true_of_mem mem
  unfold callAvoidsCut at yes
  rw [hit] at yes
  cases yes

theorem reached_of_gate {s : KernelState} (gate : Control.GateInstruction s) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, found, _⟩ := gate.location
  cases ok : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at found

theorem sources_of_targets {pc : BitVec 64} {k : StepKind} {t : BitVec 64}
    (listed : (pc, k) ∈ All.allEntries) (target : t ∈ PauseArrival.rowTargets pc k) (inside : t.toNat ∈ cutPCs) :
    pc.toNat ∈ cutSources := by
  have row := List.all_eq_true.mp rows_avoid_cut (pc, k) listed
  have hit := List.all_eq_true.mp row t target
  have contains : cutPCs.contains t.toNat = true := List.elem_eq_true_of_mem inside
  simp only [contains, Bool.not_true, Bool.false_or] at hit
  exact List.mem_of_elem_eq_true hit

end RestRoute

open PauseArrival RestRoute in
/-- A selected PID-1 instruction that leaves PID 1 selected at a cut PC ran at `cutSources`. -/
theorem cut_route {h s w i u es} (inv : Invariant installed h s w) (sb : SwitchBounds)
    (aligned : Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selu : Control.selected u) (inside : u.RIP.toNat ∈ cutPCs) :
    s.RIP.toNat ∈ cutSources := by
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · obtain ⟨k, listed, spec⟩ := All.stepSpec_of_reached (reached_of_gate gate)
    have holds := spec inv sel rfl step
    cases k with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := holds
      have user := selu.2
      rw [found] at user
      simp [phase, Task.Phase.isUser] at user
    | ord se np =>
      obtain ⟨_, _, next⟩ := holds
      have viaTarget : ∀ t, t ∈ PauseArrival.rowTargets s.RIP (.ord se np) → u.RIP = t → s.RIP.toNat ∈ cutSources :=
        fun t mem eq => sources_of_targets listed mem (eq ▸ inside)
      cases np with
      | fall n => exact viaTarget n (by simp [PauseArrival.rowTargets]) next.1
      | branch t fallOpt =>
        obtain ⟨_, _, _, _, taken | ⟨f, some, eq, _⟩⟩ := next
        · cases fallOpt <;> exact viaTarget t (by simp [PauseArrival.rowTargets]) taken
        · subst some
          exact viaTarget f (by simp [PauseArrival.rowTargets]) eq
      | callDirect t => exact viaTarget t (by simp [PauseArrival.rowTargets]) next.1
      | callIndirect t => exact viaTarget t (by simp [PauseArrival.rowTargets]) next.1
      | rep f =>
        obtain ⟨_, _, _, same | fell⟩ := next
        · exact viaTarget s.RIP (by simp [PauseArrival.rowTargets]) same
        · exact viaTarget f (by simp [PauseArrival.rowTargets]) fell
      | switch j =>
        obtain ⟨pc, bounded⟩ := next
        obtain ⟨_, ind⟩ := bounded (sb inv sel j pc)
        exact (indirect_avoid_cut _ inside ind).elim
      | ret =>
        obtain ⟨retPC, top⟩ := next
        obtain ⟨f, older, stack, ptr, saved⟩ := aligned retPC
        have cont := saved.stackTop_eq sel ptr
        rw [top, cont] at inside
        exact (frame_avoids_cut (stack ▸ List.mem_cons_self) inside).elim
  · obtain ⟨_, _, _, _, _, outside | ⟨_, e, _, _, ret, _, _, stack, cont, _, rip, _, _, _, _⟩⟩ :=
      LiveCryptoDF.liveCrypto_step_core inv live sel step
    · obtain ⟨_, range⟩ := outside
      simp only [cutPCs, List.mem_cons, List.not_mem_nil, or_false] at inside
      omega
    · have av := frame_avoids_cut (h := h) (f := ⟨e, 5⟩) (stack ▸ List.mem_cons_self)
      rw [cont, ← rip] at av
      exact (av inside).elim

/-- At a selected gate RET the invariant's own call stack heads at RSP with its slot saved
(`Arrival.aligned_own`, restated here below `Arrival.lean`). -/
theorem retAligned {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ret : Pid1Phase.RetSuccessor s) :
    ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f := by
  obtain ⟨f, older, cs, sp⟩ := ZdrInstance.pid1RetAlignedOwn inv sel ret.1 ret.2.1 ret.2.2
  exact ⟨f, older, cs, sp, ZdrInstance.pid1LiveFramesOwn inv f (cs ▸ List.mem_cons_self)⟩

/-- An instruction of PID 1 is a run decision of a selected PID 1. -/
theorem run_of_parentInstruction {s d u es} (pi : parentInstruction ⟨s, d, u, es⟩ ≠ none) :
    (∃ i, d = .run i) ∧ Control.selected s := by
  cases d with
  | run i =>
    refine ⟨⟨i, rfl⟩, ?_⟩
    by_cases c : (s.external.current == some pid1 &&
        (s.external.task? pid1).any (fun t => t.phase.isUser)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact ⟨c.1, c.2⟩
    · simp [parentInstruction, c] at pi
  | _ => simp [parentInstruction] at pi

end ProvableZdr.Gate.Proof.Cut
