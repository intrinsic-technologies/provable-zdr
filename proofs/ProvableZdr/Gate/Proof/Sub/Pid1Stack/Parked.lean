import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Census.RunCensus

/-! # PID 1's parked context

`Pid1ParkedFacts s`: every parked PID-1 context has its RIP, inside the gate text, at a reached
instruction boundary or at a syscall return point, and at a CALL to the write wrapper
(`0x400160`) its push slot lies in the gate's BSS stack. This is the state-only fact that the
`Pid1Stack` field needs when PID 1 is resumed from a parked context (proposed as a record
addition; this module proves its boot case and its step from the source tuple).

Step cases: (a) scheduling away from a selected PID 1 parks `capture s`: the RIP part comes from
the source control (`MachineControl.gateAt`; a live crypto call is outside the gate text) and the
slot bound from the source `Pid1Stack.write_caller_stack`; (b) completing a pending or blocked
call parks `entry.complete v`, whose RIP is `pc + 2` for a measured `SYSCALL` site `pc`
(`MeasuredEntry`), never a write-wrapper CALL site (`retPoints_checked`); (c) otherwise the
parked context is unchanged (`Census.nonPid1Frame_step`). A selected PID-1 run never parks
PID 1 (`Census.run_pid1_direct`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace Sub.Pid1Stack

/-- The facts of every parked PID-1 context. -/
def Pid1ParkedFacts (s : KernelState) : Prop :=
  ∀ task ctx, s.external.task? pid1 = some task → task.phase = .parked ctx →
    (0x400000 ≤ ctx.RIP.toNat → ctx.RIP.toNat < 0x407000 →
      ReleasePC.reached ctx.RIP.toNat = true ∨ ∃ pc ∈ syscallPCs, ctx.RIP = BitVec.add pc 2) ∧
    (ctx.RIP.toNat ∈ gateDirectSources 0x400160 →
      0x408000 ≤ (ctx.get .rsp - 8).toNat ∧ (ctx.get .rsp - 8).toNat + 8 ≤ 0x554728)

/-! ## The syscall return points -/

set_option maxRecDepth 8192 in
/-- Every `SYSCALL` site lies below `0x400400`; its return point `pc + 2` is not a CALL site of
the write wrapper, and when it holds a RET byte its frame is `rel 0 shared`. -/
theorem retPoints_checked :
    (Coverage.syscallRows.map Prod.fst).all (fun n =>
      decide (n < 0x400400) && !((gateDirectSources 0x400160).contains (n + 2)) &&
        (Qemu.image.byte (0x23000 + (n + 2 - 0x400000)) != 0xc3 ||
          decide (Census.FrameTable.frameOf (n + 2) = .rel 0 .shared))) = true := by
  decide +kernel

theorem retPoint_row {pc : BitVec 64} (site : pc ∈ syscallPCs) :
    (BitVec.add pc 2).toNat = pc.toNat + 2 ∧ pc.toNat + 2 ∉ gateDirectSources 0x400160 ∧
      (Qemu.image.byte (0x23000 + (pc.toNat + 2 - 0x400000)) = 0xc3 →
        Census.FrameTable.frameOf (pc.toNat + 2) = .rel 0 .shared) := by
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst := by
    rw [Coverage.syscallRows_pcs]; exact List.mem_map.mpr ⟨pc, site, rfl⟩
  have row := List.all_eq_true.mp retPoints_checked _ mem
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at row
  obtain ⟨⟨small, notSite⟩, ret⟩ := row
  refine ⟨?_, ?_, ?_⟩
  · change (pc + 2).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  · intro member
    have : (gateDirectSources 0x400160).contains (pc.toNat + 2) = true :=
      List.contains_iff_mem.mpr member
    rw [this] at notSite
    exact Bool.false_ne_true notSite.symm |>.elim
  · intro byte
    exact ret.resolve_left (fun ne => ne byte)

/-! ## Contexts -/

theorem scrub_of_parked {s : KernelState} {task ctx} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .parked ctx) : Control.scrubContext s = some ctx := by
  simp [Control.scrubContext, found, phase, bind, Option.bind, pure]

theorem parked_of_scrub {s : KernelState} {ctx} (shown : Control.scrubContext s = some ctx)
    (idle : ¬Control.selected s) : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx := by
  cases lookup : s.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shown
  | some t =>
    cases ph : t.phase with
    | parked held =>
      have eq : held = ctx := by
        simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using shown
      exact ⟨t, rfl, eq ▸ ph⟩
    | user =>
      by_cases cur : s.external.current = some pid1
      · exact (idle ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩).elim
      · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind, pure] at shown
    | _ => simp [Control.scrubContext, lookup, ph, bind, Option.bind] at shown

/-- The saved entry of a pending or blocked PID-1 call is measured. -/
theorem measured_of_carries {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Coverage.MeasuredEntry entry := by
  rcases carries with pending | ⟨wait, blocked⟩ | ⟨code, interrupted⟩
  · exact mi.pid1Ctx.pending found pending
  · exact mi.pid1Ctx.blocked found blocked
  · have saved := mi.pid1Ctx.2 task found
    rw [interrupted] at saved
    exact saved.elim

/-- The handler premises, from the PID-1 phase lemmas (`FromBoot.pid1Handlers`). -/
theorem handlers : Census.Pid1HandlerPremises :=
  ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept, Pid1Phase.start_kept,
   Pid1Phase.resume_kept⟩

/-! ## Boot and step -/

theorem Pid1ParkedFacts.boot {b s} (loaded : sBoot installed gateElf b = some s) :
    Pid1ParkedFacts s := by
  intro task ctx found phase
  obtain ⟨_, t, found', user⟩ := boot_pid1_process loaded
  rw [found] at found'
  cases found'
  rw [user] at phase
  cases phase

/-- The facts of a context parked from the selected source. -/
theorem captured {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sel : Control.selected s) :
    let ctx := Machine.ThreadContext.capture s
    (0x400000 ≤ ctx.RIP.toNat → ctx.RIP.toNat < 0x407000 →
      ReleasePC.reached ctx.RIP.toNat = true ∨ ∃ pc ∈ syscallPCs, ctx.RIP = BitVec.add pc 2) ∧
    (ctx.RIP.toNat ∈ gateDirectSources 0x400160 →
      0x408000 ≤ (ctx.get .rsp - 8).toNat ∧ (ctx.get .rsp - 8).toNat + 8 ≤ 0x554728) := by
  refine ⟨fun lo hi => .inl ?_, fun site => mi.pid1Stack.write_caller_stack sel site⟩
  exact Census.gate_reached_of_gateInstruction (inv.endpoint.refined.machine.gateAt sel lo hi)

/-- The facts of a completed measured entry. -/
theorem completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry) (v : BitVec 64) :
    let ctx := entry.complete v
    (0x400000 ≤ ctx.RIP.toNat → ctx.RIP.toNat < 0x407000 →
      ReleasePC.reached ctx.RIP.toNat = true ∨ ∃ pc ∈ syscallPCs, ctx.RIP = BitVec.add pc 2) ∧
    (ctx.RIP.toNat ∈ gateDirectSources 0x400160 →
      0x408000 ≤ (ctx.get .rsp - 8).toNat ∧ (ctx.get .rsp - 8).toNat + 8 ≤ 0x554728) := by
  obtain ⟨pc, rip, regs, _, _⟩ := measured
  have rip' : (entry.complete v).RIP = BitVec.add pc 2 :=
    (Census.syscallComplete_rip entry v).trans rip
  refine ⟨fun _ _ => .inr ⟨pc, regs.site, rip'⟩, fun site => ?_⟩
  obtain ⟨eq, notSite, _⟩ := retPoint_row regs.site
  rw [rip', eq] at site
  exact (notSite site).elim

/-- `Pid1ParkedFacts` across every accepted edge, from the source machine record and the
source fact. -/
theorem pid1Parked_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : Pid1ParkedFacts s) (step : Engine.step P s d = .next u es) :
    Pid1ParkedFacts u := by
  intro task ctx found phase
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, sel⟩ := own
    rcases Census.run_pid1_direct inv sel step task found with
      user | ⟨_, pending, _⟩ | ⟨_, trapped⟩ | ⟨_, exiting⟩ <;>
      first
      | (rw [phase] at user; cases user)
      | (rw [phase] at pending; cases pending)
      | (rw [phase] at trapped; cases trapped)
      | (rw [phase] at exiting; cases exiting)
  · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step handlers inv mi step
      (fun i hd sel => own ⟨i, hd, sel⟩)
    rcases frame.visible ctx (scrub_of_parked found phase) with prev | ⟨oldTask, entry, v, was, carries, rfl⟩
    · by_cases sel : Control.selected s
      · obtain rfl : ctx = Machine.ThreadContext.capture s :=
          Option.some.inj (prev.symm.trans (Control.activeContext sel.1 sel.2))
        exact captured inv mi sel
      · obtain ⟨t, was, parked⟩ := parked_of_scrub prev sel
        exact old t ctx was parked
    · exact completed (measured_of_carries mi was carries) v

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
