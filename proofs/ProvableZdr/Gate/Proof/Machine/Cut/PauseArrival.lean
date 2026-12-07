import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.CallSetup.ContinuationCut
import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots

/-! # Where a PID-1 instruction can enter the final wipe and the pause loop

`pause_arrival`: if a selected PID-1 instruction leaves PID 1 selected at `0x4000a7` (the terminal
REP) or in the pause loop `0x4000a9/ae/b0`, the instruction was at `0x4000a4` (the SUB before the
REP), `0x4000a7`, `0x4000a9` or `0x4000b0`.

* A gate instruction has an exact census row (`Census.All.stepSpec_of_reached`); a kernel-checked
  scan of `allEntries` (`rows_avoid`) finds no other row with a static successor in the set, and no
  jump table targets it.
* A RET returns to the continuation of a live CALL frame (the alignment premise `aligned`);
  `0x4000a7/a9/ae` are not saved continuations and no CALL row returns to `0x4000b0`.
* A live crypto call stays outside the gate text or returns above `0x4011a0`
  (`LiveCryptoDF.liveCrypto_step_core`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- The final wipe and the pause loop. -/
def pausePCs : List Nat := [0x4000a7, 0x4000a9, 0x4000ae, 0x4000b0]

/-- The instructions from which PID 1 enters `pausePCs`. -/
def pauseSources : List Nat := [0x4000a4, 0x4000a7, 0x4000a9, 0x4000b0]

namespace PauseArrival

/-- Static successors of a census row other than RET, a jump table and SYSCALL. -/
def rowTargets (pc : BitVec 64) : StepKind → List (BitVec 64)
  | .ord _ (.fall n) => [n]
  | .ord _ (.branch t none) => [t]
  | .ord _ (.branch t (some f)) => [t, f]
  | .ord _ (.callDirect t) => [t]
  | .ord _ (.callIndirect t) => [t]
  | .ord _ (.rep f) => [pc, f]
  | _ => []

def rowAvoids (p : BitVec 64 × StepKind) : Bool :=
  (rowTargets p.1 p.2).all (fun t => !(pausePCs.contains t.toNat) || pauseSources.contains p.1.toNat)

set_option maxRecDepth 8192 in
theorem rows_avoid : All.allEntries.all rowAvoids = true := by decide +kernel

theorem indirect_avoid : ∀ pc ∈ pausePCs, pc ∉ CallSetup.indirectTargets := by decide +kernel

private def callAvoids (row : GateCallSite) : Bool :=
  (BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length)).toNat != 0x4000b0

set_option maxRecDepth 8192 in
private theorem calls_avoid : gateCallSites.all callAvoids = true := by decide +kernel

/-- No live CALL frame returns into `pausePCs`. -/
theorem frame_avoids {h f} (member : f ∈ callStack h) : f.continuation.toNat ∉ pausePCs := by
  intro mem
  have saved := live_frame_continuation member
  by_cases b0 : f.continuation.toNat = 0x4000b0
  · obtain ⟨_, _, _, _, _, size⟩ := callStack_origin member
    obtain ⟨row, listed, pc, len⟩ := gateCallSite_of_length size
    have yes := List.all_eq_true.mp calls_avoid row listed
    simp only [callAvoids, bne_iff_ne, ne_eq] at yes
    apply yes
    simpa only [CallFrame.continuation, pc, ← len] using b0
  · have others : ∀ x ∈ [0x4000a7, 0x4000a9, 0x4000ae], savedContinuation x = false := by
      decide +kernel
    have inThree : f.continuation.toNat ∈ [0x4000a7, 0x4000a9, 0x4000ae] := by
      simp only [pausePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [others _ inThree] at saved
    contradiction

private theorem reached_of_gate {s : KernelState} (gate : Control.GateInstruction s) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, found, _⟩ := gate.location
  cases ok : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at found

private theorem sources_of_targets {pc : BitVec 64} {k : StepKind} {t : BitVec 64}
    (listed : (pc, k) ∈ All.allEntries) (target : t ∈ rowTargets pc k) (inside : t.toNat ∈ pausePCs) :
    pc.toNat ∈ pauseSources := by
  have row := List.all_eq_true.mp rows_avoid (pc, k) listed
  have hit := List.all_eq_true.mp row t target
  have contains : pausePCs.contains t.toNat = true := List.elem_eq_true_of_mem inside
  simp only [contains, Bool.not_true, Bool.false_or] at hit
  exact List.mem_of_elem_eq_true hit

end PauseArrival

open PauseArrival in
/-- A selected PID-1 instruction that leaves PID 1 selected in `pausePCs` ran at `pauseSources`. -/
theorem pause_arrival {h s w i u es} (inv : Invariant installed h s w) (sb : SwitchBounds)
    (aligned : Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selu : Control.selected u) (inside : u.RIP.toNat ∈ pausePCs) :
    s.RIP.toNat ∈ pauseSources := by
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
      have viaTarget : ∀ t, t ∈ rowTargets s.RIP (.ord se np) → u.RIP = t → s.RIP.toNat ∈ pauseSources :=
        fun t mem eq => sources_of_targets listed mem (eq ▸ inside)
      cases np with
      | fall n => exact viaTarget n (by simp [rowTargets]) next.1
      | branch t fallOpt =>
        obtain ⟨_, _, _, _, taken | ⟨f, some, eq, _⟩⟩ := next
        · cases fallOpt <;> exact viaTarget t (by simp [rowTargets]) taken
        · subst some
          exact viaTarget f (by simp [rowTargets]) eq
      | callDirect t => exact viaTarget t (by simp [rowTargets]) next.1
      | callIndirect t => exact viaTarget t (by simp [rowTargets]) next.1
      | rep f =>
        obtain ⟨_, _, _, same | fell⟩ := next
        · exact viaTarget s.RIP (by simp [rowTargets]) same
        · exact viaTarget f (by simp [rowTargets]) fell
      | switch j =>
        obtain ⟨pc, bounded⟩ := next
        obtain ⟨_, ind⟩ := bounded (sb inv sel j pc)
        exact (indirect_avoid _ inside ind).elim
      | ret =>
        obtain ⟨retPC, top⟩ := next
        obtain ⟨f, older, stack, ptr, saved⟩ := aligned retPC
        have cont := saved.stackTop_eq sel ptr
        rw [top, cont] at inside
        exact (frame_avoids (stack ▸ List.mem_cons_self) inside).elim
  · obtain ⟨_, _, _, _, _, outside | ⟨_, _, _, _, ret, _, _, _, _, _, rip, _, _, lo, _⟩⟩ :=
      LiveCryptoDF.liveCrypto_step_core inv live sel step
    · obtain ⟨_, range⟩ := outside
      simp only [pausePCs, List.mem_cons, List.not_mem_nil, or_false] at inside
      omega
    · rw [rip] at inside
      simp only [pausePCs, List.mem_cons, List.not_mem_nil, or_false] at inside
      have small : (BitVec.ofNat 64 ret).toNat = ret := by
        rw [BitVec.toNat_ofNat]; omega
      omega

end ProvableZdr.Gate.Proof.Cut
