import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotHist
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.FrameTable
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots
import ProvableZdr.Gate.Proof.ScrubProgress
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Contracts.Boot.Fetch

/-! The five jump-table bounds along every history, without `GateTransferCoverage`: a copy of
`CallSetup.switchBounds_of_machine_frames` whose arrival step reads the step census instead. A
step lands inside a guard path only from that path: ordinary successors by
`FrameTable.allEntries_notSwitchInterior`, RETs at measured CALL continuations, crypto returns at
measured crypto continuations, and completed syscalls at saved continuations. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs CallSetup Census Census.Prov

/-- A RET returns to the continuation of the head frame, a measured CALL. -/
theorem ret_frame {h s w} {u : KernelState} (inv : Invariant installed h s w) (live : LiveFrames h s)
    (ss : StackAndSwitch h s) (active : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (rip : u.RIP = stackTop s) :
    ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation ∧
      gateCallLength f.edge.before.RIP.toNat = some f.length := by
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨f, tail, cs, top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) ss inv active lo hi opcode
  have mem : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  exact ⟨f, tail, cs, rip.trans ((live f mem).stackTop_eq active top), len⟩

theorem not_inside {t : Nat} (c : (!switchInteriorPCs.contains t) = true) : t ∉ switchInteriorPCs := by
  intro m
  rw [List.contains_iff_mem.mpr m] at c
  simp at c

theorem cont_not_inside {f : CallFrame} (len : gateCallLength f.edge.before.RIP.toNat = some f.length) :
    f.continuation.toNat ∉ switchInteriorPCs := by
  obtain ⟨row, member, pc, l⟩ := gateCallSite_of_length len
  have saved : savedContinuation (BitVec.add row.pc (BitVec.ofNat 64 row.form.length)).toNat = true :=
    List.all_eq_true.mp FrameTable.gateCallSites_savedCont row member
  intro inside
  have bad : (!savedContinuation f.continuation.toNat) = true :=
    List.all_eq_true.mp FrameTable.savedCont_not_switchInterior _ inside
  have eq : f.continuation = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := by
    unfold CallFrame.continuation; rw [pc, l]
  rw [eq, saved] at bad
  simp at bad

private theorem interior_bounds : ∀ n ∈ switchInteriorPCs, 0x400000 ≤ n ∧ n < 0x407000 := by decide

/-- A PID-1 instruction that lands inside a guard path runs from that path. -/
theorem guard_source {h s w i u es} (inv : Invariant installed h s w) (live : LiveFrames h s)
    (ss : StackAndSwitch h s) (active : Control.selected s) (old : SwitchGuarded s)
    (step : Engine.step P s (.run i) = .next u es) (row : Pid1Phase.RunRow s u)
    (inside : u.RIP.toNat ∈ switchInteriorPCs) : s.RIP.toNat ∈ switchGuardPCs := by
  rcases inv.endpoint.refined.machine.control active with gate | crypto
  · obtain ⟨k, mem, spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    apply Classical.byContradiction
    intro notGuard
    have ng : switchGuardPCs.contains s.RIP.toNat = false := by
      cases c : switchGuardPCs.contains s.RIP.toNat
      · rfl
      · exact absurd (List.contains_iff_mem.mp c) notGuard
    have chk := List.all_eq_true.mp FrameTable.allEntries_notSwitchInterior _ mem
    have hs := spec inv active rfl step
    cases k with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := hs
      have user := active.2
      rw [← row.task, found] at user
      simp [phase, Task.Phase.isUser] at user
    | ord se np =>
      obtain ⟨_, _, np'⟩ := hs
      simp only [FrameTable.entryNotSwitchInterior, ng, Bool.false_eq_true, ↓reduceIte] at chk
      cases np with
      | fall nxt => exact not_inside chk (np'.1 ▸ inside)
      | branch tgt fallOpt =>
        obtain ⟨_, _, _, _, alt⟩ := np'
        cases fallOpt with
        | none =>
          rcases alt with e | ⟨_, e, _⟩
          · exact not_inside chk (e ▸ inside)
          · cases e
        | some fl =>
          simp only [Bool.and_eq_true] at chk
          rcases alt with e | ⟨g, e, r, _⟩
          · exact not_inside chk.1 (e ▸ inside)
          · cases e; exact not_inside chk.2 (r ▸ inside)
      | callDirect tgt => exact not_inside chk (np'.1 ▸ inside)
      | callIndirect tgt => exact not_inside chk (np'.1 ▸ inside)
      | rep fl =>
        simp only [Bool.and_eq_true] at chk
        obtain ⟨_, _, _, alt⟩ := np'
        rcases alt with e | e
        · exact not_inside chk.1 (e ▸ inside)
        · exact not_inside chk.2 (e ▸ inside)
      | switch j =>
        obtain ⟨atPC, target⟩ := np'
        have bound := SwitchGuarded.bound old active j atPC
        have one := List.all_eq_true.mp chk _ (List.mem_range.mpr bound)
        exact not_inside one ((target bound).1 ▸ inside)
      | ret =>
        obtain ⟨ret, rip⟩ := np'
        obtain ⟨f, _, _, cont, len⟩ := ret_frame inv live ss active ret rip
        exact cont_not_inside len (cont ▸ inside)
  · obtain ⟨_, _, _, alt⟩ := LiveCryptoDF.liveCrypto_step_stack inv crypto active step
    rcases alt with ⟨_, out, _⟩ | ⟨_, _, _, _, r, _, call, _, _, _, urip, _, _, _, small, _⟩
    · have := interior_bounds _ inside
      omega
    · have cont := List.all_eq_true.mp FrameTable.cryptoCalls_cont_not_switchInterior _ call.call
      have val : u.RIP.toNat = r := by rw [urip]; exact Nat.mod_eq_of_lt (by omega)
      exact absurd (val ▸ inside) (not_inside cont)

theorem guard_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (live : LiveFrames h s) (ss : StackAndSwitch h s)
    (step : Engine.step P s d = .next u es) (old : SwitchGuarded s) : SwitchGuarded u := by
  intro ctx seen
  by_cases inside : ctx.RIP.toNat ∈ switchInteriorPCs
  · by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      rcases pid1_run_row_or_syscall inv active step with row | ⟨task, entry, found, phase, _⟩
      · have selected : Control.selected u := ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext selected.1 selected.2))
        have source := guard_source inv live ss active old step row inside
        exact switchGuardedCtx_of_guard_step inv.endpoint.refined.machine active
          (old _ (Control.activeContext active.1 active.2)) source step
      · simp [Control.scrubContext, found, phase, bind, Option.bind] at seen
    · have handlers : Pid1HandlerPremises :=
        ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept, Pid1Phase.start_kept,
          Pid1Phase.resume_kept⟩
      have frame := (nonPid1Frame_step handlers inv mi step (fun i eq sel => own ⟨i, eq, sel⟩)).1
      rcases frame.visible _ seen with prior | ⟨task, entry, val, found, held, rfl⟩
      · exact old _ prior
      · have saved := (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) held).continuation
        have excluded := List.all_eq_true.mp FrameTable.savedCont_not_switchInterior _ inside
        change (!savedContinuation entry.returnPoint.rip.toNat) = true at excluded
        simp [saved] at excluded
  · exact switchGuardedCtx_of_not_interior inside

theorem guarded_boot {s w} (inv : Invariant installed [] s w) : SwitchGuarded s := by
  have r := inv.reached
  generalize hh : ([] : List Edge) = hist at r
  cases r with
  | boot ok loaded =>
    intro ctx seen
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    have pc := Control.bootContext entry (boot_pid1_process loaded).2 ctx seen
    apply switchGuardedCtx_of_not_interior
    rw [pc]
    decide
  | snoc => simp at hh

/-- The jump-table guards hold at every reached prefix. -/
theorem switch_guarded : ∀ (n : Nat) {h : List Edge} {s : KernelState}, h.length = n → Base h s →
    SwitchGuarded s := by
  intro n
  induction n with
  | zero =>
    intro h s len b
    obtain rfl := List.eq_nil_of_length_eq_zero len
    obtain ⟨w, inv⟩ := b.inv
    exact guarded_boot inv
  | succ n ih =>
    intro h s len b
    obtain ⟨pre, e, rfl, plen⟩ := snoc_of_length len
    obtain ⟨b0, rfl, step⟩ := b.last
    obtain ⟨w0, inv0⟩ := b0.inv
    obtain ⟨_, live, ss⟩ := b.archive pre e [] rfl
    exact guard_step inv0 b0.mi live ss step (ih plen b0)

theorem Base.guarded {h s} (b : Base h s) : SwitchGuarded s := switch_guarded _ rfl b

end ProvableZdr.Gate.Proof.Sub.MTruncate
