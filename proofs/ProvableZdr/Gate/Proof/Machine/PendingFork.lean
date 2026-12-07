import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ReplayStep
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.Proof.Machine.Extra.PipesInside.Step
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ChildQueues
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpSource

/-! # PID 1's pending `fork` across one edge

A pending `fork` of PID 1 is selected: PID 1 issues it while selected, a switch away from a calling
task is refused, and the reply that completes it returns PID 1 to user mode (`fork_current`, by
induction over the archive, as in `ForkHistory.forkPendingStatuses_of_prior`). So the only edges
whose target has PID 1 calling `fork` are its issue at `0x400214`, a scheduling decision for PID 1
itself (which changes nothing), and a network event (`edge_origin`). The issue gets the record
from the source fork setup (`Pid1Prov.forkPendingSetup_at_issue_of_table`); the other two keep it.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace PendingFork

/-- PID 1 calling `fork` is the selected task. -/
def Current (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    Engine.syscallNumber entry.context = 57 → s.external.current = some pid1

/-- Copy of the private `ForkHistory.pendingSyscall_of_lookup`. -/
private theorem pendingSyscall_of_lookup {k : KernelData} {t : Task} {entry : SyscallEntry}
    (cur : k.current = some pid1) (found : k.task? pid1 = some t)
    (phase : t.phase = .syscall entry) :
    ∃ call : KernelData.PendingSyscall k pid1,
      k.pendingSyscall? pid1 = some call ∧ call.task = t ∧ call.entry = entry := by
  cases hp : k.pendingSyscall? pid1 with
  | none =>
    unfold KernelData.pendingSyscall? KernelData.taskAt? at hp
    simp only [cur, Option.bind_eq_bind] at hp
    split at hp
    · rename_i hpres
      have htaskEq : (k.task? pid1).get hpres = t :=
        Option.some.inj ((Option.get_mem hpres).symm.trans found)
      have hpend : ({ present := hpres } : KernelData.TaskAt k pid1).task.phase.syscallEntry?.isSome = true := by
        change ((k.task? pid1).get hpres).phase.syscallEntry?.isSome = true
        rw [htaskEq, phase]; rfl
      simp only [Option.bind_some, hpend, ↓reduceDIte, pure, reduceCtorEq] at hp
    · rename_i hnot
      exact (hnot (Option.isSome_of_eq_some found)).elim
  | some call =>
    obtain ⟨_, found', phase'⟩ := pendingSyscall_lookup call
    obtain rfl := Option.some.inj (found'.symm.trans found)
    have hEntry : call.entry = entry := Task.Phase.syscall.inj (phase'.symm.trans phase)
    exact ⟨call, rfl, rfl, hEntry⟩

/-- Copy of the private `ForkHistory.syscall_row_57`. -/
private theorem syscall_row_57 {pc : BitVec 64}
    (row : (pc.toNat, 57) ∈ Coverage.syscallRows) : pc = 0x400214 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Coverage.syscallRows, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at row
  rcases row with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact h.1 | exact absurd h.2 (by decide)

/-- Copy of the private `ForkHistory.bitvec_add2_inj`. -/
private theorem bitvec_add2_inj {a b : BitVec 64} (h : BitVec.add a 2 = BitVec.add b 2) : a = b := by
  have h1 : a + 2 = b + 2 := h
  have h2 := congrArg (fun x => x - 2) h1
  simpa using h2

/-- Copy of the private `ForkHistory.schedule_current_same_local`. -/
private theorem schedule_current_same {s u : KernelState} {tid es}
    (current : s.external.current = some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : u = s := by
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    Engine.schedule, Id.run] at step
  split at step
  · rename_i target _
    cases ph : target.task.phase <;> simp [ph] at step <;>
      exact (Step.Result.next.inj step).1.symm
  · contradiction

/-- The `returns` case of the private `ForkHistory.completeSyscall_pid1_ne_pending`, read at the
target's PID-1 task: a completed PID-1 call that returns leaves PID 1 not calling. -/
private theorem returns_not_calling {s u : KernelState} {r : Syscalls.Result} {es value}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns value)
    (done : Engine.completeSyscall P s pid1 r = .next u es) {task : Task} {entry : SyscallEntry}
    (found : u.external.task? pid1 = some task) (phase : task.phase = .syscall entry) : False := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
  split at done <;> try contradiction
  -- lean-x86: a returned restart code ends at one of two gaps.
  split at done
  · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? pid1 with
  | none => simp [caller] at done
  | some c =>
    simp only [caller] at done
    have readyRes : Files.DeliveryReady
        (Engine.resumeSyscall {s with external := r.kernel} c (c.entry.complete value)).external := by
      refine ⟨ready.root, ?_, ready.actions⟩
      change ((r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1).map _ = _
      rw [task?_setTask]
      simp only [↓reduceIte]
      have old := ready.init
      rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
      exact old
    have kept := Coverage.Kept.default_delivery readyRes done
    obtain ⟨old, was, phKept⟩ := kept.saved task found
    have wasUser : (Engine.resumeSyscall {s with external := r.kernel} c
        (c.entry.complete value)).external.task? pid1 = some {c.task with phase := .user} := by
      change (r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1 = _
      rw [task?_setTask]
      simp
    obtain rfl := Option.some.inj (was.symm.trans wasUser)
    rw [phase] at phKept
    rcases phKept with h1 | ⟨_, h2⟩
    · cases h1
    · cases h2

/-- A kept PID-1 phase that is a pending `fork` was the same pending `fork`: a blocked PID-1 call
is not `fork` (`Pid1Ctx.blocked_number`). -/
private theorem kept_calling {s : KernelState} (mi : MachineInv s) {old : Task} {entry : SyscallEntry}
    (was : s.external.task? pid1 = some old) (kept : Coverage.PhaseKept old.phase (.syscall entry))
    (nr : Engine.syscallNumber entry.context = 57) : old.phase = .syscall entry := by
  rcases kept with same | ⟨_, blocked⟩
  · exact same
  · exact (mi.pid1Ctx.blocked_number was blocked (by rw [nr]; rfl)).elim

/-- How an accepted edge can end with PID 1 calling `fork`. -/
inductive Origin (s : KernelState) (d : Decision) (u : KernelState) : Prop where
  /-- PID 1's `SYSCALL` at the fork site. -/
  | issue (on : Control.selected s) (pc : s.RIP = 0x400214) (nr : s.regValue .rax = 57)
      (i : StepInputs) (run : d = .run i)
  /-- A scheduling decision for the selected PID 1, which changes nothing. -/
  | same (eq : u = s)
  /-- A network event. -/
  | network (id : SocketId) (event : Socket.NetworkEvent) (net : d = .network id event)

theorem edge_origin {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (cur : Current s) (step : Engine.step P s d = .next u es)
    {task : Task} {entry : SyscallEntry} (found : u.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (nr : Engine.syscallNumber entry.context = 57) :
    Origin s d u := by
  have nrNat : (Engine.syscallNumber entry.context).toNat = 57 := by rw [nr]; rfl
  cases d with
  | run inputs =>
    by_cases active : Control.selected s
    · rcases Census.pid1_run_row_or_syscall inv active step with
        row | ⟨t', entry', lookup, ph', issued⟩
      · have user0 := active.2
        rw [← row.task, found] at user0
        simp [phase, Task.Phase.isUser] at user0
      · obtain rfl := Option.some.inj (lookup.symm.trans found)
        obtain rfl := Task.Phase.syscall.inj (ph'.symm.trans phase)
        obtain ⟨pc, hret, regs, hrax, _⟩ := target.pid1Ctx.pending found phase
        have hpc : pc = 0x400214 := syscall_row_57 (nrNat ▸ regs.row)
        have hrip : s.RIP = 0x400214 :=
          bitvec_add2_inj (issued.ret.symm.trans (hret.trans (hpc ▸ rfl)))
        have hraxS : s.regValue .rax = 57 := issued.rax.symm.trans (hrax.trans nr)
        exact .issue active hrip hraxS inputs rfl
    · obtain ⟨old, was, kept⟩ := (Pid1Phase.run_other inv mi active step).task task found
      rcases kept with kept | ⟨_, parked⟩
      · rw [phase] at kept
        have calling := kept_calling mi was kept nr
        have current := cur old entry was calling nr
        simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ite_false] at step
        cases hu : s.external.userExecution? pid1 with
        | none => rw [hu] at step; contradiction
        | some exec =>
          refine (active ⟨current, ?_⟩).elim
          rw [TaskAt.lookup exec.toTaskAt]
          simpa using exec.user
      · rw [phase] at parked; cases parked
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    have kept := ChildKept.schedule ready step
    obtain ⟨old, was, rel⟩ := kept.tasks pid1 task found
    have calling : old.phase = .syscall entry := rel.2.2.1 entry phase
    have current := cur old entry was calling nr
    by_cases same : tid = pid1
    · subst same
      exact .same (schedule_current_same current step)
    · have rej := VM.engine_schedule_other_pending (p := P) current was calling same
      rw [rej] at step
      contradiction
  | reply answers =>
    rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, cur0, branches⟩
    · obtain ⟨_, facts⟩ := mi.procs
      simp [KernelData.notifyParent, facts.noNotification] at notify
    · rcases branches with ⟨call0, r, pend0, ran, done⟩ | ⟨task0, work, r, f0, ph0, ran, done⟩ |
        ⟨task0, _, f0, ph0, _, _⟩ | ⟨task0, ctx0, addr0, result0, f0, ph0, ran0, done0⟩
      · obtain ⟨handled, _⟩ := Pid1Phase.handler_kept inv mi pend0 ran
        have hkept := handled.1.trans (Coverage.Kept.complete handled.2.1 handled.2.2 done)
        obtain ⟨old, was, phKept⟩ := hkept.saved task found
        rw [phase] at phKept
        have calling := kept_calling mi was phKept nr
        have current := cur old entry was calling nr
        obtain rfl : tid = pid1 := Option.some.inj (cur0.symm.trans current)
        obtain ⟨_, found0, phase0⟩ := pendingSyscall_lookup call0
        obtain rfl := Option.some.inj (found0.symm.trans was)
        have sameEntry : call0.entry = entry := Task.Phase.syscall.inj (phase0.symm.trans calling)
        have number : Engine.syscallNumber call0.entry.context = 57 := sameEntry ▸ nr
        obtain ⟨_, value, out⟩ := ForkRows.pending mi call0 number ran
        exact (returns_not_calling handled.2.1 out done found phase).elim
      · obtain ⟨handled, _⟩ := Pid1Phase.exit_kept inv mi cur0 f0 ph0 ran
        have hkept := handled.1.trans (Coverage.Kept.complete handled.2.1 handled.2.2 done)
        obtain ⟨old, was, phKept⟩ := hkept.saved task found
        rw [phase] at phKept
        have calling := kept_calling mi was phKept nr
        have current := cur old entry was calling nr
        obtain rfl : tid = pid1 := Option.some.inj (cur0.symm.trans current)
        obtain rfl := Option.some.inj (f0.symm.trans was)
        rw [ph0] at calling
        cases calling
      · exact (ChildCases.noExecPhase mi f0 ph0).elim
      · by_cases hpid : tid = pid1
        · subst hpid
          have hs := mi.pid1Ctx.2 task0 f0
          rw [ph0] at hs
          exact hs.elim
        · obtain ⟨keptStart, readyStart⟩ := Pid1Phase.start_kept inv mi cur0 f0 ph0 ran0
          have readyMod : Files.DeliveryReady
              (result0.kernel.modifyTask tid fun t => {t with phase := .user}) := by
            refine ⟨readyStart.root, ?_, readyStart.actions⟩
            change ((result0.kernel.modifyTask tid fun t => {t with phase := .user}).task? pid1).map _ = _
            rw [task?_modifyTask, ite_eq_right hpid]
            exact readyStart.init
          have keptMod : Coverage.Kept result0.kernel
              (result0.kernel.modifyTask tid fun t => {t with phase := .user}) :=
            ⟨fun new hnew => by
              rw [task?_modifyTask, ite_eq_right hpid] at hnew
              exact ⟨new, hnew, Coverage.PhaseKept.refl _⟩, id⟩
          have hkept := keptStart.trans (keptMod.trans (Coverage.Kept.default_delivery readyMod done0))
          obtain ⟨old, was, phKept⟩ := hkept.saved task found
          rw [phase] at phKept
          have calling := kept_calling mi was phKept nr
          have current := cur old entry was calling nr
          exact (hpid (Option.some.inj (cur0.symm.trans current))).elim
  | resume tid answers =>
    obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
    obtain ⟨kept, _⟩ := Pid1Phase.resume_kept inv mi ran
    obtain ⟨old, was, phKept⟩ := kept.saved task found
    rw [phase] at phKept
    have calling := kept_calling mi was phKept nr
    have current := cur old entry was calling nr
    obtain ⟨call0, pend0, _, entry0⟩ := pendingSyscall_of_lookup current was calling
    obtain ⟨_, facts⟩ := mi.procs
    have domain : ProcessDomain s.external none := facts.fork call0 pend0 (entry0 ▸ nr)
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨_, _, _, bfound, _, off, _⟩ :=
      Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi tid) ran
    have member : tid ∈ s.external.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some bfound)
    rcases domain.task tid member with init | none
    · subst init
      exact (off current).elim
    · cases none
  | network id event => exact .network id event rfl
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- PID 1 calling `fork` is selected, at every invariant state with the machine fields along its
archive. -/
theorem fork_current {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pmi : ∀ e ∈ h, MachineInv e.before) : Current s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded =>
    intro task entry found phase _
    obtain ⟨_, init, hinit, huser⟩ := boot_pid1_process loaded
    obtain rfl := Option.some.inj (hinit.symm.trans found)
    rw [huser] at phase
    cases phase
  | @snoc pre s0 d s1 es _ step ih =>
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length ⟨s0, d, s1, es⟩ (by simp)
    have inv0 : Invariant installed pre s0 w0 := by simpa using inv0Raw
    have mi0 : MachineInv s0 := pmi ⟨s0, d, s1, es⟩ (by simp)
    have pmi0 : ∀ x ∈ pre, MachineInv x.before := fun x hx => pmi x (by simp [hx])
    have cur0 : Current s0 := ih inv0 mi0 pmi0
    intro task entry found phase nr
    rcases edge_origin inv0 mi0 mi cur0 step found phase nr with ⟨on, pc, _, i, rfl⟩ | rfl | ⟨id, event, rfl⟩
    · obtain ⟨t0, _, ran⟩ := launch_syscall_entry inv0 on (Or.inl pc) i
      obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans ran)
      change (Syscall.pending s0 pid1 t0 i.bits).external.current = some pid1
      simp only [Syscall.pending]
      exact on.1
    · exact cur0 task entry found phase nr
    · have v := Pid1View.network step
      rw [v.current]
      exact cur0 task entry ((v.task pid1).symm.trans found) phase nr

/-- The pending-fork record across one accepted edge. A target with PID 1 calling `fork` comes
from the issue at `0x400214` (the source `fork` setup gives the record,
`Pid1Prov.forkPendingSetup_at_issue_of_table`), from a scheduling decision that changes nothing, or
from a network event, which keeps PID 1's task, memory, descriptor tables and the targets of its
descriptions (`network_child_tables`, `Pid1View.held_back`). -/
theorem pendingFork_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fork : Extra.ForkSetupAt s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) :
    Extra.PendingForkAt u := by
  intro task entry found phase nr
  have cur := fork_current inv src.machine src.prefixMachine
  rcases edge_origin inv src.machine target cur step found phase nr with
    ⟨on, pc, rax, i, rfl⟩ | rfl | ⟨id, event, rfl⟩
  · exact Pid1Prov.forkPendingSetup_at_issue_of_table inv on pc rax fork step task entry found phase nr
  · exact src.extra.pendingFork task entry found phase nr
  · obtain ⟨tasks, spaces, backing, _, tables, _⟩ := network_child_tables step
    have v := Pid1View.network step
    have found0 : s.external.task? pid1 = some task := (v.task pid1).symm.trans found
    obtain ⟨rbx, ret, stack, input, output, cloexec, pipes⟩ :=
      src.extra.pendingFork task entry found0 phase nr
    have byte (a : Nat) : Extra.taskByte u pid1 a = Extra.taskByte s pid1 a := by
      simp only [Extra.taskByte, KernelData.task?, KernelData.space?, tasks, spaces, backing]
    have bytes {a : Nat} {bs : List UInt8} (old : Extra.taskBytes s pid1 a bs) :
        Extra.taskBytes u pid1 a bs :=
      fun j small => (byte _).trans (old j small)
    have flag (fd : Nat) : Extra.descriptorCloexec u pid1 fd = Extra.descriptorCloexec s pid1 fd := by
      simp only [Extra.descriptorCloexec, KernelData.task?, KernelData.fileTable?, tasks, tables]
    have pipe {n : DescriptorNumber} {after : OpenFile} {a : PipeId}
        (held : descriptorFile? u pid1 n = some after) (kind : after.target = .pipe a) :
        ∃ before, descriptorFile? s pid1 n = some before ∧ before.target = .pipe a := by
      obtain ⟨before, prior, same⟩ := v.held_back held
      refine ⟨before, prior, ?_⟩
      rcases same with eq | ⟨_, _, bad, _⟩
      · rw [← eq]; exact kind
      · rw [kind] at bad; cases bad
    refine ⟨rbx, ret, bytes stack, bytes input, bytes output,
      fun fd value got => cloexec fd value ((flag fd).symm.trans got), ?_⟩
    intro inf outf a b iFound oFound iTarget oTarget
    obtain ⟨i0, i0Found, i0Target⟩ := pipe iFound iTarget
    obtain ⟨o0, o0Found, o0Target⟩ := pipe oFound oTarget
    exact pipes i0 o0 a b i0Found o0Found i0Target o0Target

end PendingFork

namespace InvariantExtra

/-- The record across one accepted edge. Only the components' step obligations in
`Machine/Extra.lean` are open; the pending-fork record is `PendingFork.pendingFork_step` and the
engine occupancy is `InvariantExtra.engineOccupied_step` (`Machine/EngineOccupied.lean`). -/
theorem step {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (accepted : Engine.step P s d = .next u es)
    (edge : EdgeFactsBefore installed ⟨s, d, u, es⟩) :
    InvariantExtra (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨live, stack⟩ := Sub.Pid1Stack.stack_step_of_source inv src accepted
  obtain ⟨rest, noKvm⟩ := prefixRest_step inv src target accepted
  exact ⟨Census.transfers_step_local Coverage.retTransfer_of_machineStack
      Receive.pid1VisibleKept_closed inv src.machine src.prefixMachine src.extra.transfers accepted,
    live, stack, rest, noKvm,
    pid1Calls_step inv src (fun on site ran => Sub.Kept.pid1WriteBoundsAtIssue_of_spill Pid1Prov.outputSpill inv src on site ran)
      target accepted,
    session_step inv src (readFrameEntry_of_source inv src) target accepted,
    engineOccupied_step inv src target accepted,
    childSetup_step inv src src.extra.pendingFork target accepted,
    PendingFork.pendingFork_step inv src (forkSetup_of_source inv src) target accepted,
    childTrack_step inv src target accepted,
    src.extra.modelCursor.step (modelFiles_edge inv src target accepted),
    stop_step_from_source Pid1Prov.wait4NotAnyAtIssue inv src target accepted,
    replay_step inv src accepted edge,
    modelOwned_step inv src target accepted,
    Sub.Pid1Stack.Pid1Frames.step inv src.machine src.prefixMachine (src.extra.prefixData src.machine)
      src.extra.noKvmDevice src.extra.stack.toSS src.extra.liveFrames
      src.extra.pid1Frames (Pid1Prov.readReturnFrame_of_source inv src)
      (Pid1Prov.killReturnBase_of_source inv src)
      (Pid1Prov.cleanupReturnFrame_of_source inv src)
      (Pid1Prov.memsetReturnFrame_of_source inv src)
      (Pid1Prov.encoderReturnBase_of_source inv src)
      (Pid1Prov.childWrapperExclusion_of_source inv src)
      (Pid1Prov.pointerTransfer_of_source inv src)
      (fun split => (src.past split).1.2.pid1Frames) accepted,
    Sub.PhaseWindows.parentIsolation_step inv src src.extra.parentIsolation accepted,
    Boot.bootLedger_step inv (Sub.Kept.parts_of_src src) (Sub.Kept.past_of_src src)
      src.extra.transfers src.extra.bootLedger target accepted,
    Extra.pipesInside_step src.extra.pipesInside inv src accepted,
    KfSigkill.ChildQueues.childQueues_step inv src src.extra.childQueues target accepted,
    Sub.KfFields.Interp.noInterpreter_step inv src src.extra.noInterpreter accepted⟩

end InvariantExtra

end ProvableZdr.Gate.Proof
