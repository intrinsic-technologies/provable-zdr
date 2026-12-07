import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.TopTable
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource

/-! # The `Pid1Stack` field across a run

Restated leaf `Fields.Pid1Stack.step_run_of_source` (`Machine/Invariant.lean`): the PID-1 stack
field at the target of a run, from the source record. The witness history is this execution's
`h ++ [e]`.

* An edge that is not a selected PID-1 run: `pid1Stack_nonRun` (`NonRun.lean`).
* A selected PID-1 run:
  - live frames at the target: `stack_step_of_source` (`StackSource.lean`);
  - the RET alignment: PID 1's next RIP is a successor its census row names, a jump-table or
    indirect-call target, or the continuation of a live CALL frame. Each such PC that holds a
    `RET` opcode has a `RET` row (`retOk`, checked over the census), so the chain component of
    the target `Pid1Frames` (`TopOk` at offset 0) puts the top live slot at `RSP`;
  - the write-caller bound: each direct caller of `0x400160` has a one-point `RSP` interval inside
    the BSS stack (`writeSources_ok`), and the target `Pid1RspBounds` puts `RSP` in it. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open CallSetup Census

namespace Sub.Pid1Stack

/-- A PC outside the gate text, or one whose byte is not `RET`, or a `RET` row. -/
def retOk (n : Nat) : Bool :=
  !(decide (0x400000 ≤ n) && decide (n < 0x407000) &&
      Qemu.image.byte (0x23000 + (n - 0x400000)) == 0xc3) || retTop n

/-- The static successors of one census row. -/
def succRet (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .sys => true
  | .ord _ np =>
    match np with
    | .fall n => retOk n.toNat
    | .branch t fo => retOk t.toNat && (match fo with | some f => retOk f.toNat | none => true)
    | .callDirect t => retOk t.toNat
    | .callIndirect t => retOk t.toNat
    | .rep f => retOk p.1.toNat && retOk f.toNat
    | .switch _ => true
    | .ret => true

/-- The continuation of a CALL row. -/
def contRet (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => retOk (BitVec.add (n := 64) p.1 (BitVec.ofNat 64 n)).toNat
  | _ => true

/-- The `RSP` interval of a direct caller of `0x400160`. -/
def writeSourceOk (pc : Nat) : Bool :=
  match rspRange pc with
  | some (lo, hi) => decide (0x408008 ≤ lo) && decide (hi ≤ 0x554728)
  | none => false

set_option maxRecDepth 65536 in
theorem allEntries_succRet : All.allEntries.all succRet = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem allEntries_contRet : All.allEntries.all contRet = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem indirect_retOk : indirectTargets.all retOk = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem writeSources_ok : (gateDirectSources 0x400160).all writeSourceOk = true := by
  decide +kernel

theorem retOk_sound {n : Nat} (ok : retOk n = true) (lo : 0x400000 ≤ n) (hi : n < 0x407000)
    (op : Qemu.image.byte (0x23000 + (n - 0x400000)) = 0xc3) : retTop n = true := by
  simpa [retOk, lo, hi, op] using ok

/-- The continuation of a live CALL frame: its CALL row pushes `f.length` (as in
`frame_source`). -/
theorem cont_retOk {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) : retOk f.continuation.toNat = true := by
  obtain ⟨origin, i, dec, sel, ord, len⟩ := callStack_origin member
  obtain ⟨pre, tail, split⟩ := List.append_of_mem origin
  obtain ⟨v, src⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using src
  have step := reached_edge_step inv.reached origin
  rw [dec] at step
  obtain ⟨kind, mem, spec⟩ := All.stepSpec_of_reached (reached_of_call len)
  have pushed := stackChange_call (es := f.edge.events) sel ord len
  have ok := List.all_eq_true.mp allEntries_contRet _ mem
  cases kind with
  | sys =>
    have ok2 := List.all_eq_true.mp allEntries_rspOk _ mem
    simp only [entryRspOk, Bool.and_eq_true] at ok2
    have keeps := ok2.2
    simp only [gateKeepsFrames, Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
    rw [keeps.1.2] at len
    cases len
  | ord se np =>
    have holds := (spec before sel rfl step).2.1
    cases se with
    | callPush n =>
      rw [holds.2] at pushed
      cases pushed
      exact ok
    | keep | add _ | setConst _ | fromR12 | retireConst _ | retPop =>
      rw [holds.2] at pushed
      cases pushed

/-- A context whose RIP is a `RET` row has its top live slot at `RSP`. -/
theorem retTop_slot {cs : List CallFrame} {ctx : Machine.ThreadContext} (top : TopOk cs ctx)
    (rt : retTop ctx.RIP.toNat = true) : ∃ f tail, cs = f :: tail ∧ ctx.get .rsp = f.slot := by
  unfold TopOk at top
  unfold retTop at rt
  cases hT : topSpec ctx.RIP.toNat with
  | free => rw [hT] at rt; cases rt
  | empty => rw [hT] at rt; cases rt
  | offs ds =>
    rw [hT] at rt top
    obtain ⟨f, tail, hcs, d, dm, slot⟩ := top
    have d0 : d = 0 := by
      simp only [List.all_eq_true, beq_iff_eq] at rt
      exact rt d dm
    subst d0
    exact ⟨f, tail, hcs, BitVec.eq_of_toNat_eq (by omega)⟩

/-- PID 1's RIP after its own step satisfies `retOk`. -/
theorem own_retOk {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) : retOk u.RIP.toNat = true := by
  rcases inv.endpoint.refined.machine.control active with gate | liveC
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    have ok := List.all_eq_true.mp allEntries_succRet _ mem
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      have user : task.phase.isUser = true := by simpa [found] using selU.2
      rw [phase] at user
      cases user
    | ord se np =>
      obtain ⟨_, holds, next⟩ := spec
      cases np with
      | fall n =>
        rw [next.1]
        simpa [succRet] using ok
      | branch t fo =>
        obtain ⟨_, _, _, _, dest⟩ := next
        simp only [succRet, Bool.and_eq_true] at ok
        rcases dest with d | ⟨f, same, d, _⟩
        · rw [d]; exact ok.1
        · subst same
          rw [d]
          simpa using ok.2
      | callDirect t =>
        rw [next.1]
        simpa [succRet] using ok
      | callIndirect t =>
        rw [next.1]
        simpa [succRet] using ok
      | rep fl =>
        simp only [succRet, Bool.and_eq_true] at ok
        rcases next.2.2.2 with d | d
        · rw [d]; exact ok.1
        · rw [d]; exact ok.2
      | switch j =>
        obtain ⟨hripJ, hbound⟩ := next
        have hlt : (j.index s).toNat < j.count := src.extra.stack.toSS.switch.bound active j hripJ
        exact List.all_eq_true.mp indirect_retOk _ (hbound hlt).2
      | ret =>
        have top := List.all_eq_true.mp allEntries_topOk _ mem
        have rt : retTop s.RIP.toNat = true := by
          cases se with
          | retPop =>
            simp only [entryTopOk, rowTopOk, Bool.and_eq_true] at top
            exact top.2
          | callPush n =>
            simp only [entryTopOk, rowTopOk, nextTop, Bool.and_eq_true] at top
            obtain ⟨_, t⟩ := top
            split at t <;> cases t
          | keep | add _ | setConst _ | fromR12 | retireConst _ =>
            simp only [entryTopOk, rowTopOk, nextTop] at top
            split at top <;> cases top
        have shownS := Control.activeContext active.1 active.2
        have at_ : TopOk (callStack h) (Machine.ThreadContext.capture s) :=
          src.extra.pid1Frames.2.2.1.visible _ shownS
        obtain ⟨f, tail, hcs, hrsp⟩ := retTop_slot at_ rt
        have mem' : f ∈ callStack h := hcs ▸ List.mem_cons_self
        have topS : stackTop s = f.continuation :=
          (src.extra.liveFrames f mem').stackTop_eq active hrsp
        rw [next.2.trans topS]
        exact cont_retOk inv mem'
  · obtain ⟨_, _, _, ret⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
    rcases ret with ⟨_, out, _⟩ | ⟨pre, e, suffix, im, r, hsplit, _, hcs, hcont, _, urip, _⟩
    · unfold retOk
      rcases out with lt | ge
      · simp [show ¬ 0x400000 ≤ u.RIP.toNat by omega]
      · simp [show ¬ u.RIP.toNat < 0x407000 by omega]
    · have mem : (⟨e, 5⟩ : CallFrame) ∈ callStack h := hcs ▸ List.mem_cons_self
      rw [urip, ← hcont]
      exact cont_retOk inv mem

/-- The write-caller bound at a direct caller of `0x400160`. -/
theorem write_bounds {u : KernelState} (ok : RspOk (Machine.ThreadContext.capture u))
    (site : u.RIP.toNat ∈ gateDirectSources 0x400160) :
    0x408000 ≤ (pushAddr u).toNat ∧ (pushAddr u).toNat + 8 ≤ 0x554728 := by
  have w := List.all_eq_true.mp writeSources_ok _ site
  unfold writeSourceOk at w
  cases r : rspRange u.RIP.toNat with
  | none => rw [r] at w; cases w
  | some p =>
    obtain ⟨lo, hi⟩ := p
    rw [r] at w
    simp only [Bool.and_eq_true, decide_eq_true_eq] at w
    have b := ok lo hi r
    change lo ≤ (stackPtr u).toNat ∧ (stackPtr u).toNat ≤ hi at b
    change 0x408000 ≤ (stackPtr u - 8).toNat ∧ (stackPtr u - 8).toNat + 8 ≤ 0x554728
    rw [BitVec.toNat_sub]
    have lt := (stackPtr u).isLt
    have e8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [e8]
    omega

/-- REPLACES `Fields.Pid1Stack.step_run`: the PID-1 stack field across a run, from the source
record. -/
theorem step_run_of_source' {h s w u es i} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.run i) = .next u es) :
    Coverage.Pid1Stack u := by
  by_cases own : Control.selected s
  · have framesU := Pid1Frames.step inv src.machine src.prefixMachine (src.extra.prefixData src.machine)
      src.extra.noKvmDevice src.extra.stack.toSS src.extra.liveFrames src.extra.pid1Frames
      (Pid1Prov.readReturnFrame_of_source inv src) (Pid1Prov.killReturnBase_of_source inv src)
      (Pid1Prov.cleanupReturnFrame_of_source inv src)
      (Pid1Prov.memsetReturnFrame_of_source inv src)
      (Pid1Prov.encoderReturnBase_of_source inv src)
      (Pid1Prov.childWrapperExclusion_of_source inv src)
      (Pid1Prov.pointerTransfer_of_source inv src)
      (fun split => (src.past split).1.2.pid1Frames) step
    have stk := stack_step_of_source inv src step
    refine ⟨⟨h ++ [⟨s, .run i, u, es⟩], inv.reached.snoc step, stk.1, ?_⟩, ?_⟩
    · intro selU lo hi op
      have shown := Control.activeContext selU.1 selU.2
      have rt := retOk_sound (own_retOk inv src own step selU) lo hi op
      exact retTop_slot (framesU.2.2.1.visible _ shown) rt
    · intro selU site
      exact write_bounds (framesU.2.1.visible _ (Control.activeContext selU.1 selU.2)).1 site
  · have notOwn : ∀ j, (Decision.run i) = .run j → ¬Control.selected s := fun _ _ => own
    exact pid1Stack_nonRun inv src src.extra.pid1Frames.1 step notOwn
      (liveFrames_nonRun inv src (fun split => (src.past split).1.2.pid1Frames) step notOwn)

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
