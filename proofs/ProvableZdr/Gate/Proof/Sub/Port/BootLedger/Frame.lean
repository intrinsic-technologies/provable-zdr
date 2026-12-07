import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Init
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.NoCallEdges.Visible

/-! # Boot ledger: frame lemmas

Shared facts the walk and call parts use, the ledger step for edges while PID 1 carries no call
(`visible_step`).

* `Stage.Holds.quiet`: an edge with no completed or resumed call and no socket output keeps
  every stage.
* `run_frame`: a selected PID-1 instruction (ordinary or `SYSCALL` issue) is such an edge and
  keeps PID 1's descriptors and every socket's peer.
* `run_state`: the `only` and `phase` components across a selected PID-1 instruction.
* `visible_step`: any other edge while PID 1 is selected or parked (no carried call).
* `carried_chain`: a carried call's saved position is inside a wrapper. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- Step lemma for `bootLedger_step`. -/
theorem Stage.Holds.quiet {st : Stage} {h : List Edge} {e : Edge} (call : e.call = none)
    (out : e.events.filterMap installed.vsock.output = []) (old : st.Holds h) :
    st.Holds (h ++ [e]) :=
  K1.holds_quiet call out old

/-- Part of `bootLedger_step`: a selected PID-1
instruction, including a `SYSCALL` issue, completes no call, emits no socket output and keeps
PID 1's descriptor table and every socket's peer. -/
theorem run_frame {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    (∀ st : Stage, st.Holds h → st.Holds (h ++ [⟨s, .run i, u, es⟩])) ∧
    (∀ fd, descriptorFile? u pid1 fd = descriptorFile? s pid1 fd) ∧
    (∀ f, installed.vsock.peer u f = installed.vsock.peer s f) := by
  obtain ⟨none, same⟩ := K1.pid1_run_frame mi active.1 step
  subst none
  exact ⟨fun st old => Stage.Holds.quiet rfl rfl old, K1.descriptor_of_fview same,
    K1.peer_of_fview same⟩

/-- A selected PID-1 instruction keeps every socket object. -/
theorem run_sockets {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t :=
  K1.sockets_of_fview (K1.pid1_run_frame mi active.1 step).2

/-- Step lemma for `bootLedger_step`. -/
theorem run_state {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (st : BootState h s) :
    LinuxUserProofs.VM.OnlyTask u pid1 ∧
      (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session.phase = .attest ∧
      rawAt installed (h ++ [⟨s, .run i, u, es⟩]) = ByteArray.empty := by
  obtain ⟨none, same⟩ := K1.pid1_run_frame parts.machine active.1 step
  subst none
  have log := (ReceiveEndSilent.pid1_run_silent parts.machine active.1 step).2
  have mon := (Successor.run_observations (h := h) (i := i) active.1 log).2
  refine ⟨K1.onlyTask_of_fview same st.only, by rw [mon]; exact st.phase, ?_⟩
  simpa [rawAt, vsockOut, history] using st.session

/-- Part of `bootLedger_step`: an accepted edge that is not
a selected PID-1 instruction, while PID 1 carries no call (it is selected or parked). -/
theorem visible_step {h s w d u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (st : BootState h s) (site : siteAt h s = .boot)
    (enterU : enterSite u = none) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (idle : ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) :
    BootState (h ++ [⟨s, d, u, es⟩]) u := by
  exact K1.visible_core inv parts st step notOwn idle

/-- Part of `bootLedger_step`: a carried call was issued
from a wrapper: its saved `SYSCALL` position is a `wrapperRow` position. -/
theorem carried_chain {h s w task entry mode} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s) (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (row : bootRow h s mode (Pid1Prov.savedIssueContext entry)) :
    callers h ∈ markerChains ∨ callers h ∈ socketChains := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
  have at_ : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  have range : 0x40000f < pc.toNat ∧ pc.toNat < 0x400510 := by
    have all : syscallPCs.all (fun p => decide (0x40000f < p.toNat ∧ p.toNat < 0x400510)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all pc regs.site)
  have entry : ¬ pc.toNat ≤ 0x40000a := by omega
  have main : pc.toNat < 0x400980 := by omega
  have beat : pc.toNat < 0x400560 := by omega
  rcases bootRow_chain row with c | c | (c | c | c) | c | c
  all_goals first
    | exact .inl c
    | exact .inr c
    | (exfalso
       unfold bootRow at row
       rw [c] at row
       simp only [entryRow, mainRow, connectRow, heartbeatRow, at_, if_neg entry, if_pos main,
         if_pos beat, if_pos range.2] at row <;> omega)

end ProvableZdr.Gate.Proof.Boot
