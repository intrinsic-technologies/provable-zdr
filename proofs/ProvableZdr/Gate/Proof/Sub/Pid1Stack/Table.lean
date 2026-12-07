import ProvableZdr.Gate.Proof.Sub.Pid1Stack.TableDef
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.TableHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Step
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.TableReturn
import ProvableZdr.Gate.Proof.Pid1Prov.Step
import ProvableZdr.Gate.Proof.Pid1Prov.Issue
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Boot and step of the PID-1 table

`Pid1Table` (`TableDef.lean`) across every accepted edge, by the decision and PID 1's position.
Each case calls its supplier by name:
* boot: `boot_table_at_first_instruction`;
* a selected gate instruction with no `SYSCALL`: `Pid1Prov.userStep` (`Census.Prov.Preserves`);
* a selected `SYSCALL`: `Pid1Prov.savedIssue_of_table` (`Pid1Prov/Issue.lean`);
* a step inside a live crypto call: `crypto_return_table`;
* an edge that does not run PID 1: `nonRun_table_step_of_frames`, which takes the live-slot
  bounds (`frame_slot_bounds`) and the source `PrefixData` and `NoKvmDevice`.

While PID 1 is selected its phase is `.user`, so the parked and pending positions are empty. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs CallSetup Census
open Census.Prov

namespace Sub.Pid1Stack

theorem phase_of_selected {s : KernelState} {task : Task} (sel : Control.selected s)
    (found : s.external.task? pid1 = some task) : task.phase = .user := by
  have hu : task.phase.isUser = true := by simpa [found] using sel.2
  exact phase_user hu

/-- The table at a selected state: only the live registers are a position. -/
theorem Pid1Table.of_selected {cs : List Edge} {u : KernelState} (sel : Control.selected u)
    (here : (gateTable (ThreadContext.capture u).RIP.toNat).isSome →
      HoldsAt gateTable cs u (ThreadContext.capture u)) : Pid1Table cs u := by
  refine ⟨fun _ row => here row, fun task found => ?_⟩
  have user := phase_of_selected sel found
  refine ⟨fun ctx ph => (by rw [user] at ph; cases ph), fun entry c => ?_⟩
  rw [user] at c
  rcases c with c | ⟨_, c⟩ | ⟨_, c⟩ <;> cases c

theorem reached_of_row {pc : Nat} (row : (gateTable pc).isSome) : ReleasePC.reached pc = true := by
  unfold gateTable at row
  split at row
  · assumption
  · cases row

theorem row_of_reached {pc : Nat} (r : ReleasePC.reached pc = true) : (gateTable pc).isSome := by
  simp [gateTable, r]

theorem Pid1Table.boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    Pid1Table [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  exact .of_selected sel fun _ => Sub.Pid1Sites.boot_table_at_first_instruction ok loaded

/-- RET alignment at a selected state, from the source stack alignment. -/
theorem retAligned {h s w} (ss : StackAndSwitch h s) (inv : Invariant installed h s w)
    (active : Control.selected s) : RetAlignedAt h s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch)
    ss inv active

/-- A selected gate instruction. -/
theorem table_gate {h s w i u es} (inv : Invariant installed h s w) (ss : StackAndSwitch h s)
    (live : LiveFrames h s) (old : Pid1Table h s)
    (machines : ∀ e ∈ h, MachineInv e.before) (archive : TableArchive gateTable h)
    (readFrame : ReadReturnFrame h s) (killBase : KillReturnBase h s)
    (cleanupFrame : CleanupReturnFrame h s)
    (memsetFrame : MemsetReturnFrame h s) (encoderBase : EncoderReturnBase h s)
    (child : ChildWrapperExclusion s) (pointers : PointerTransferFor gateTable Pid1Prov.pointerTransferPair h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    Pid1Table (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  have facts : HoldsAt gateTable h s (ThreadContext.capture s) := old.1 active (row_of_reached reached)
  by_cases site : s.RIP ∈ CallSetup.syscallPCs
  · obtain ⟨task, entry, found, phase, issued, _⟩ := Census.stepSpec_of_syscall site inv active rfl step
    refine ⟨fun selU _ => ?_, fun t found' => ?_⟩
    · have user := phase_of_selected selU found
      rw [phase] at user
      cases user
    · cases Option.some.inj (found.symm.trans found')
      refine ⟨fun ctx ph => (by rw [phase] at ph; cases ph), fun e c _ => ?_⟩
      rw [phase] at c
      rcases c with c | ⟨_, c⟩ | ⟨_, c⟩
      · cases c
        exact Pid1Prov.savedIssue_of_table issued facts _ _
      · cases c
      · cases c
  · obtain ⟨kind, _, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨_, _, _, _, issued, _⟩ := spec
      exact absurd issued.site site
    | ord se np =>
      obtain ⟨row, _, _⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      exact .of_selected selU fun r =>
        Pid1Prov.userStep inv active live (retAligned ss inv active) machines archive
          readFrame killBase cleanupFrame memsetFrame encoderBase child pointers site facts step (reached_of_row r)

/-- `Pid1Table` across every accepted edge. -/
theorem Pid1Table.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external) (ss : StackAndSwitch h s)
    (live : LiveFrames h s) (old : Pid1Table h s)
    (readFrame : ReadReturnFrame h s) (killBase : KillReturnBase h s)
    (cleanupFrame : CleanupReturnFrame h s)
    (memsetFrame : MemsetReturnFrame h s) (encoderBase : EncoderReturnBase h s)
    (child : ChildWrapperExclusion s) (pointers : PointerTransferFor gateTable Pid1Prov.pointerTransferPair h s)
    (archR : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Table pre x.before)
    (step : Engine.step P s d = .next u es) : Pid1Table (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · exact table_gate inv ss live old machines
        (fun split selected reached => (arch split).1 selected (row_of_reached reached))
        readFrame killBase cleanupFrame memsetFrame encoderBase child pointers active gate step
    · obtain ⟨_, _, selU, _⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
      exact .of_selected selU fun row =>
        Sub.Pid1Crypto.crypto_return_table inv old arch liveC active step row
  · exact Sub.Pid1Table.nonRun_table_step_of_frames inv mi pk noKvm
      (fun _ m => frame_slot_bounds inv archR m) old.1 old.2 step
      (fun i hd sel => own ⟨i, hd, sel⟩)

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
