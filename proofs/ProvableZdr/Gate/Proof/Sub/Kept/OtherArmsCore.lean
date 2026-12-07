import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsRow
import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Proof.RecordedContext
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

/-! # The REP caller's trace into `gate_phase`

The parts of `OtherArms.lean` that read no global premise: the REP trace's tags (`replyPC`,
`replyTag`, `reply_step`), the caller named by the frames (`reply_site`), `gate_phase`'s entry up
to the JA (`replyGuardPath`), and the tag at the end of a recorded REP trace from the machine
invariants of the history's earlier states (`reply_context_on`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge

namespace Sub.Kept

/-! ## The REP caller's trace into `gate_phase` -/

/-- The instructions of the REP caller's trace: its four loads and CALL, `record_phase`, then
`gate_phase`'s prologue and dispatch (`readyPrepPC`). -/
def replyPC (j : Nat) : BitVec 64 :=
  if j < 5 then CallSetup.PhaseCaller.reply.path.pc j else readyPrepPC j

/-- What the trace keeps before its `j`-th instruction: EDX is `0x82` from the load at `0x400ec3`;
the LEA sets `eax = 0x81`; the two compares set the flags of the taken JA and JE. -/
def replyTag (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  if j ≤ 2 then True
  else if j ≤ 17 then (ctx.get .rdx).setWidth 32 = 0x82
  else if j = 18 then (ctx.get .rdx).setWidth 32 = 0x82 ∧ (ctx.get .rax).setWidth 32 = 0x81
  else if j = 19 then
    (ctx.get .rdx).setWidth 32 = 0x82 ∧ condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = true
  else if j = 20 then (ctx.get .rdx).setWidth 32 = 0x82
  else if j = 21 then condHolds 4 (StatusFlags.ofRFLAGS ctx.RFLAGS) = true
  else False

set_option maxRecDepth 8192 in
/-- One step of the REP trace keeps its tag (the REP case of `ReadySealCaller.other_step`). -/
theorem reply_step (j : Fin 21) {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = replyPC j)
    (tag : replyTag j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ replyTag (j.val+1) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  have keep (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components)
      (old : (s.regValue .rdx).setWidth 32 = 0x82) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 = 0x82 := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff), same ▸ old⟩
  have call (length : gateCallLength s.RIP.toNat = some 5)
      (old : (s.regValue .rdx).setWidth 32 = 0x82) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 = 0x82 := by
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length length
    have same : u.regValue .rdx = s.regValue .rdx := row.register m on ip step 2 (by decide)
    exact ⟨Receive.selected_of_tables on (row.enter m on ip step).2.2.2.1, same ▸ old⟩
  obtain ⟨n, limit⟩ := j
  match n with
  | 0 =>
    have ext := (phase_load_rdi .reply m on pc step).1
    exact ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), trivial⟩
  | 1 =>
    have ext := (phase_keep_rdi .reply (pc := CallSetup.PhaseCaller.reply.path.pc 1)
      List.mem_cons_self m on pc step).1
    exact ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), trivial⟩
  | 2 =>
    have ext := (phase_keep_rdi .reply (pc := CallSetup.PhaseCaller.reply.path.pc 2) (by simp)
      m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), ?_⟩
    change (u.regValue .rdx).setWidth 32 = 0x82
    rw [show u.regValue .rdx = 130 from (F400980P1.row400ec3.step m on pc step).1.writes]
    decide
  | 3 => exact keep F400980P1.row400ec8 pc (by exact of_decide_eq_true rfl) tag
  | 4 =>
    apply call _ tag
    rw [pc]
    change gateCallLength (CallSetup.PhaseCaller.reply.path.pc 4).toNat = some 5
    decide +kernel
  | 5 => exact keep F400014.row400014 pc (by exact of_decide_eq_true rfl) tag
  | 6 => exact keep F400014.row400016 pc (by exact of_decide_eq_true rfl) tag
  | 7 => exact keep F400014.row400019 pc (by exact of_decide_eq_true rfl) tag
  | 8 => exact call (by rw [pc]; exact (by decide +kernel : gateCallLength 0x400020 = some 5)) tag
  | 9 => exact keep F4011a0P00.row4011a0 pc (by exact of_decide_eq_true rfl) tag
  | 10 => exact keep F4011a0P00.row4011a1 pc (by exact of_decide_eq_true rfl) tag
  | 11 => exact keep F4011a0P00.row4011a3 pc (by exact of_decide_eq_true rfl) tag
  | 12 => exact keep F4011a0P00.row4011a5 pc (by exact of_decide_eq_true rfl) tag
  | 13 => exact keep F4011a0P00.row4011a7 pc (by exact of_decide_eq_true rfl) tag
  | 14 => exact keep F4011a0P00.row4011a9 pc (by exact of_decide_eq_true rfl) tag
  | 15 => exact keep F4011a0P00.row4011aa pc (by exact of_decide_eq_true rfl) tag
  | 16 => exact keep F4011a0P00.row4011b1 pc (by exact of_decide_eq_true rfl) tag
  | 17 =>
    have old : (s.regValue .rdx).setWidth 32 = 0x82 := tag
    obtain ⟨next, rdx⟩ := keep F4011a0P00.row4011b4 pc (by exact of_decide_eq_true rfl) old
    obtain ⟨_, rax, _, _⟩ := dispatcher_lea_effect m on pc step
    refine ⟨next, rdx, ?_⟩
    change (u.regValue .rax).setWidth 32 = 0x81
    rw [rax, old]
    decide
  | 18 =>
    have old : (s.regValue .rdx).setWidth 32 = 0x82 ∧ (s.regValue .rax).setWidth 32 = 0x81 := tag
    obtain ⟨tables, regs, fall⟩ := dispatcher_cmp_effect m on pc step
    refine ⟨Receive.selected_of_tables on tables, ?_, ?_⟩
    · change (u.regValue .rdx).setWidth 32 = 0x82
      rw [regs]
      exact old.1
    · change condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = true
      cases c : condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS)
      · have le := fall c
        rw [old.2] at le
        exact absurd le (by decide)
      · rfl
  | 19 =>
    have old : (s.regValue .rdx).setWidth 32 = 0x82 ∧
        condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := tag
    obtain ⟨tables, regs, _⟩ := dispatcher_ja_effect m on pc step
    refine ⟨Receive.selected_of_tables on tables, ?_⟩
    change (u.regValue .rdx).setWidth 32 = 0x82
    rw [regs]
    exact old.1
  | 20 =>
    have old : (s.regValue .rdx).setWidth 32 = 0x82 := tag
    have eff := (F4011a0P00.row4012ad.step m on pc step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff), ?_⟩
    have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) 0x82).ZF :=
      eff.flags.2.2.2.1
    change condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = true
    rw [condHolds_4, zf, old]
    decide
  | n+21 => omega

/-- The REP caller's recorded trace followed by `dispatch`. -/
def replyTrace (dispatch : List (BitVec 64)) : List (BitVec 64) :=
  ((List.range 4).map CallSetup.PhaseCaller.reply.path.pc ++
    [CallSetup.PhaseCaller.reply.callPC, 0x400014, 0x400016, 0x400019, 0x400020]) ++ dispatch

/-- `reply_context` from the machine invariants of the history's earlier states. -/
theorem reply_context_on (dispatch : List (BitVec 64)) (n : Nat) (bound : n ≤ 21)
    (size : (replyTrace dispatch).length = n)
    (check : ∀ j : Fin n, (replyTrace dispatch)[j.val]? = some (replyPC j.val))
    {h s w pre body} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (sel : Control.selected s) (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = replyTrace dispatch) :
    replyTag n (Machine.ThreadContext.capture s) := by
  let pcs := replyTrace dispatch
  have first : body.filterMap parentInstruction = CallSetup.PhaseCaller.reply.path.pc 0 :: pcs.tail :=
    recorded
  obtain ⟨idle, e, tail, parts, silent, atFirst, _⟩ := List.filterMap_eq_cons_iff.mp first
  have filtered : (e :: tail).filterMap parentInstruction = pcs := by
    have empty := List.filterMap_eq_nil_iff.mpr silent
    simpa only [parts, List.filterMap_append, empty, List.nil_append] using recorded
  have cut : h = (pre ++ idle) ++ e :: tail := by rw [split, parts, List.append_assoc]
  have dst := cut ▸ inv
  have q : ∀ x ∈ (pre ++ idle) ++ e :: tail, MachineInv x.before := cut ▸ machine
  obtain ⟨_, _, on, _⟩ := parentInstruction_source atFirst
  obtain ⟨step, path⟩ := last_segment (e := e) dst.reached
  have all : DispatcherPath e.before (e :: tail) s := by
    cases e; exact .cons step (fun _ => trivial) path
  obtain ⟨final, seen, result⟩ := context_on_trace_when (n := n) replyPC replyTag
    (fun g => ∀ x ∈ g, MachineInv x.before) (fun q x m => q x (List.mem_append_left _ m))
    (fun q => q _ (List.mem_append_right _ (List.mem_singleton_self _)))
    Receive.pid1VisibleKept_closed
    (fun j {_ _ _ _ _ _} _ => reply_step ⟨j.val, Nat.lt_of_lt_of_le j.isLt bound⟩)
    all q dst 0 (Control.activeContext on.1 on.2) (by simp [replyTag]) (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j, by omega⟩)
  exact Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2)) ▸ result

/-- The frames of a recorded caller trace name the caller; under the chain `[0x400020, 0x400eca]`
it is REP. -/
theorem reply_site {h : List Edge} {site : CallSetup.PhaseCaller}
    (chain : [0x400020, 0x400eca] <+: callSites h)
    (frames : [0x400025, (site.callPC + 5).toNat] <+:
      (callStack h).map (fun f => f.continuation.toNat)) :
    site = .reply := by
  obtain ⟨t, ht⟩ := chain
  obtain ⟨t', ht'⟩ := frames
  unfold callSites at ht
  cases hc : callStack h with
  | nil => rw [hc] at ht; simp at ht
  | cons f1 rest =>
    cases rest with
    | nil => rw [hc] at ht; simp at ht
    | cons f2 rest =>
      rw [hc] at ht ht'
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht ht'
      have f2mem : f2 ∈ callStack h := by rw [hc]; simp
      obtain ⟨_, _, _, _, _, len⟩ := callStack_origin f2mem
      rw [← ht.2.1] at len
      have l5 : f2.length = 5 :=
        Option.some.inj (len.symm.trans (by decide +kernel : gateCallLength 0x400eca = some 5))
      have rip : f2.edge.before.RIP = 0x400eca := BitVec.eq_of_toNat_eq ht.2.1.symm
      have cont : f2.continuation.toNat = 0x400ecf := by
        unfold CallFrame.continuation
        rw [rip, l5]
        rfl
      have key : (site.callPC + 5).toNat = 0x400ecf := ht'.2.1.trans cont
      revert key
      cases site <;> intro key <;> first | rfl | exact absurd key (by decide +kernel)

/-- `gate_phase`'s entry up to the JA. -/
def replyGuardPath : InstructionPath := ⟨fun j => readyPrepPC (9+j), 10⟩

end Sub.Kept
end ProvableZdr.Gate.Proof
