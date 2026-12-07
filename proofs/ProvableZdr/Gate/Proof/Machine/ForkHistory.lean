import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs
import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Fork descriptor history and PID-1 FD-site theorems (`_of_prior` / `_of_frames`)

Standalone module sitting strictly above `Census` and `Pid1ForkDescriptors` and strictly below
`Fields/Fds`, `Fields/ChildFds`, `Fields/ChildCalls`, and `Machine/Invariant`:

1. `forkPendingStatuses_of_prior`: exact statement of `ChildCases.forkPendingStatuses`, taking
   only prefix `MachineInv` (`pmi : ∀ e ∈ h, MachineInv e.before`), closed directly from
   `(pmi e).fds.2.2.2` (`ForkPipeStatuses`), `Procs.NoChildAtFork`, and
   `Census.pid1_run_row_or_syscall`.
2. `forkArrivalDescriptors_of_frames`, `pid1BootOpenSite_of_frames`, `pid1SocketSite_of_frames`,
   `pid1ModelOpenSite_of_frames`, `pid1Pipe2Site_of_frames`: proved from one unified forward
   FD/BSS-ownership invariant parameterized by `pmi`, `Census.FramesAt h`, and `BssFdSlotsStep`. -/

namespace ProvableZdr.Gate.Proof.ForkHistory
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

/-! ## Section 1: `forkPendingStatuses_of_prior` -/

private theorem forkDescriptors_transport {s u : KernelState}
    (h : Pid1Cases.ForkDescriptors s)
    (rows : Pid1SlotsBack s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables)
    (opened : u.external.openFiles = s.external.openFiles)
    (t : Task) (hit : u.external.task? pid1 = some t) :
    Pid1Cases.ForkDescriptors u := by
  obtain ⟨b, was, eq⟩ := rows.task t hit
  have same (n : Nat) : descriptorFile? u pid1 n = descriptorFile? s pid1 n := by
    simp [descriptorFile?, hit, was, KernelData.fileTable?, eq, tables, opened]
  obtain ⟨i, o, a, p, hi, ho, rest⟩ := h
  exact ⟨i, o, a, p, (same 2).trans hi, (same 5).trans ho, rest⟩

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

private theorem completeSyscall_pid1_ne_pending {s u : KernelState} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (noExec : ∀ entry stack, r.outcome ≠ .executes entry stack)
    (done : Engine.completeSyscall P s pid1 r = .next u es)
    (call : KernelData.PendingSyscall u.external pid1) : False := by
  obtain ⟨sel, found, phase⟩ := pendingSyscall_lookup call
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
    split at done <;> try contradiction
    split at done <;> try contradiction
    -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
    all_goals try (exfalso; revert done; (repeat' split) <;> simp; done)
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
      obtain ⟨old, was, phKept⟩ := kept.saved call.task found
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
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
    split at done <;> try contradiction
    split at done
    · cases done
      exact Option.some_ne_none pid1 sel.symm
    · split at done <;> try contradiction
      split at done <;> try contradiction
      cases done
      exact Option.some_ne_none pid1 sel.symm
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done
    split at done <;> try contradiction
    split at done <;> try contradiction
    rename_i hnone
    cases done
    have hcur : r.kernel.current = some pid1 := sel
    exact hnone (by simp [hcur])
  | executes entry stack => exact (noExec entry stack out).elim
  | restores context fp => exact (noRestore context fp out).elim

private theorem syscall_row_57 {pc : BitVec 64}
    (row : (pc.toNat, 57) ∈ Coverage.syscallRows) : pc = 0x400214 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Coverage.syscallRows, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at row
  rcases row with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact h.1 | exact absurd h.2 (by decide)

private theorem bitvec_add2_inj {a b : BitVec 64} (h : BitVec.add a 2 = BitVec.add b 2) : a = b := by
  have h1 : a + 2 = b + 2 := h
  have h2 := congrArg (fun x => x - 2) h1
  simpa using h2

private theorem schedule_current_same_local {s u : KernelState} {tid es}
    (current : s.external.current = some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : u = s := by
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    Engine.schedule, Id.run] at step
  split at step
  · rename_i target _
    cases ph : target.task.phase <;> simp [ph] at step <;>
      exact (Step.Result.next.inj step).1.symm
  · contradiction

private theorem resume_ne_pending_fork {pre : List Edge} {s0 s1 : KernelState} {w0 tid answers es}
    (inv0 : Invariant installed pre s0 w0) (mi0 : MachineInv s0)
    (step : Engine.step P s0 (.resume tid answers) = .next s1 es)
    (call : KernelData.PendingSyscall s1.external pid1)
    (number : Engine.syscallNumber call.entry.context = 57) : False := by
  obtain ⟨sel1, found1, phase1⟩ := pendingSyscall_lookup call
  obtain ⟨r, ran, hs1Eq⟩ := Resume.resume_cases step
  have hExt1 : s1.external = r.kernel := congrArg (fun st : KernelState => st.external) hs1Eq
  obtain ⟨kept, _⟩ := Pid1Phase.resume_kept inv0 mi0 ran
  have cur0 : s0.external.current = some pid1 := kept.selected (hExt1 ▸ sel1)
  obtain ⟨old, was, phKept⟩ := kept.saved call.task (hExt1 ▸ found1)
  rw [phase1] at phKept
  have ph0 : old.phase = .syscall call.entry := by
    rcases phKept with same | ⟨wait, blk⟩
    · exact same
    · have hne57 := mi0.pid1Ctx.blocked_number was blk
      have h57 : (Engine.syscallNumber call.entry.context).toNat = 57 := by rw [number]; rfl
      exact (hne57 h57).elim
  obtain ⟨call0, pend0, _, hentry0⟩ := pendingSyscall_of_lookup cur0 was ph0
  obtain ⟨_, facts0⟩ := mi0.procs
  have hnr0 : Engine.syscallNumber call0.entry.context = 57 := by
    rw [hentry0]; exact number
  have dom0 : ProcessDomain s0.external none := facts0.fork call0 pend0 hnr0
  have ready := Files.DeliveryReady.of_process mi0.pid1.pid1Process mi0.defaultActions
  obtain ⟨_, _, _, bfound, bphase, _, _⟩ :=
    Resume.resume_rows ready mi0.sockets (ChildCases.reachedWaits inv0 mi0 tid) ran
  have bmem : tid ∈ s0.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some bfound)
  have htid : tid = pid1 := by
    rcases dom0.task tid bmem with h1 | h2
    · exact h1
    · cases h2
  rw [htid] at bfound
  obtain rfl := Option.some.inj (was.symm.trans bfound)
  rw [ph0] at bphase
  cases bphase

/-- Induction on the actual history of a selected pending PID-1 fork. Only the
issue, same-task scheduling and network events can lead to this state. The
issue callback can use any prefix evidence closed under removing the last edge. -/
theorem forkPending_of_issue {R : KernelState → SyscallEntry → Prop} {A : List Edge → Prop}
    (restrict : ∀ h e, A (h ++ [e]) → A h)
    (issue : ∀ {pre s w i u es}, Invariant installed pre s w → A pre →
      (∀ e ∈ pre, MachineInv e.before) → MachineInv s → Control.selected s →
      s.RIP = 0x400214 → s.regValue .rax = 57 → Engine.step P s (.run i) = .next u es →
      ∀ call : KernelData.PendingSyscall u.external pid1, R u call.entry)
    (network : ∀ {s u : KernelState} {id event es entry}, Engine.step P s (.network id event) = .next u es →
      R s entry → R u entry)
    {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pmi : ∀ e ∈ h, MachineInv e.before) (archive : A h)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 57) : R s call.entry := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded =>
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, init, hinit, huser⟩ := boot_pid1_process loaded
    obtain rfl := Option.some.inj (hinit.symm.trans found)
    rw [huser] at phase
    cases phase
  | @snoc pre s0 d s1 es _ step ih =>
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length ⟨s0, d, s1, es⟩ (by simp)
    have inv0 : Invariant installed pre s0 w0 := by simpa using inv0Raw
    have mi0 : MachineInv s0 := pmi ⟨s0, d, s1, es⟩ (by simp)
    have pmi0 : ∀ x ∈ pre, MachineInv x.before := fun x hx => pmi x (by simp [hx])
    have past := restrict pre ⟨s0,d,s1,es⟩ archive
    obtain ⟨sel1, found1, phase1⟩ := pendingSyscall_lookup call
    cases d with
    | run inputs =>
      by_cases active : Control.selected s0
      · rcases Census.pid1_run_row_or_syscall inv0 active step with
          row | ⟨t', entry', lookup, ph', issued⟩
        · have user0 := active.2
          rw [← row.task, found1] at user0
          simp [phase1, Task.Phase.isUser] at user0
        · obtain rfl := Option.some.inj (lookup.symm.trans found1)
          obtain rfl := Task.Phase.syscall.inj (ph'.symm.trans phase1)
          obtain ⟨pc, hret, regs, hrax, _⟩ := mi.pid1Ctx.pending found1 phase1
          have hnrNat : (Engine.syscallNumber call.entry.context).toNat = 57 := by
            rw [number]; rfl
          have hpc : pc = 0x400214 := syscall_row_57 (hnrNat ▸ regs.row)
          have hrip0 : s0.RIP = 0x400214 :=
            bitvec_add2_inj (issued.ret.symm.trans (hret.trans (hpc ▸ rfl)))
          have hrax0 : s0.regValue .rax = 57 :=
            issued.rax.symm.trans (hrax.trans number)
          exact issue inv0 past pmi0 mi0 active hrip0 hrax0 step call
      · cases hcur : s0.external.current with
        | none => simp [Engine.step, hcur] at step
        | some tid =>
          have hne : tid ≠ pid1 := by
            rintro rfl
            simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ite_false] at step
            cases hu : s0.external.userExecution? pid1 with
            | none => rw [hu] at step; contradiction
            | some exec =>
              refine active ⟨hcur, ?_⟩
              rw [TaskAt.lookup exec.toTaskAt]
              simpa using exec.user
          have hkept : Coverage.Kept s0.external s1.external := by
            simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ite_false] at step
            cases hu : s0.external.userExecution? tid with
            | none => rw [hu] at step; contradiction
            | some exec =>
              simp only [hu] at step
              cases ran : Attempt.run P s0 exec inputs with
              | completed next =>
                rw [ran] at step; cases step
                exact Coverage.Kept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs exec (.inl ran)
              | syscall next =>
                simp only [ran] at step
                cases cf : next.external.userExecution? tid with
                | none => rw [cf] at step; contradiction
                | some caller =>
                  rw [cf] at step; cases step
                  exact (Coverage.Kept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs exec
                    (.inr (.inl ran))).trans
                    ⟨Coverage.Pid1Kept.setTask _ tid _ (fun eq => (hne eq).elim), id⟩
              | trap fault next =>
                simp only [ran] at step
                cases reached : next.external.taskAt? tid with
                | none => rw [reached] at step; contradiction
                | some ref =>
                  rw [reached] at step
                  have prior := Coverage.Kept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
                    inputs exec (.inr (.inr ⟨_, ran⟩))
                  obtain ⟨root, groups, threads⟩ :=
                    Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs exec
                      (.inr (.inr ⟨fault, ran⟩))
                  apply prior.trans
                  apply Coverage.Kept.trapped_default ref (root.trans mi0.pid1.pid1Process.rootNamespace) _ _ step
                  · obtain ⟨t, found, group, _, _⟩ := mi0.pid1.pid1Process.task
                    apply Option.map_eq_some_iff.mp
                    rw [threads, found, Option.map_some, group]
                  · intro p present sig
                    have before : s0.external.process? ref.task.process = some p := by
                      simpa only [KernelData.process?, groups] using present
                    rcases mi0.defaultActions _ _ before sig with default | ignored
                    · simp [Engine.forcedHandler, default]
                    · simp [Engine.forcedHandler, ignored]
              | reject | gap => rw [ran] at step; contradiction
          have hcur0 := hkept.selected sel1
          rw [hcur] at hcur0
          exact (hne (Option.some.inj hcur0)).elim
    | schedule tid =>
      have ready := Files.DeliveryReady.of_process mi0.pid1.pid1Process mi0.defaultActions
      have kept := ChildKept.schedule ready step
      have cur0 : s0.external.current = some pid1 := kept.called pid1 call.task call.entry found1 phase1 sel1
      obtain ⟨old, was, rel⟩ := kept.tasks pid1 call.task found1
      have ph0 : old.phase = .syscall call.entry := rel.2.2.1 call.entry phase1
      by_cases htid : tid = pid1
      · subst htid
        obtain rfl := schedule_current_same_local cur0 step
        exact ih inv0 mi0 pmi0 past call number
      · have rej := VM.engine_schedule_other_pending (p := P) cur0 was ph0 htid
        rw [rej] at step
        contradiction
    | reply answers =>
      rcases Coverage.reply_cases mi0.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, cur0, branches⟩
      · obtain ⟨_, facts⟩ := mi0.procs
        simp [KernelData.notifyParent, facts.noNotification] at notify
      · rcases branches with ⟨call0, r, pend0, ran, done⟩ | ⟨task0, work, r, f0, ph0, ran, done⟩ |
          ⟨task0, _, f0, ph0, _, _⟩ | ⟨task0, ctx0, addr0, result0, f0, ph0, ran0, done0⟩
        · obtain ⟨handled, noExec⟩ := Pid1Phase.handler_kept inv0 mi0 pend0 ran
          have hkept := handled.1.trans (Coverage.Kept.complete handled.2.1 handled.2.2 done)
          have hcur0 : s0.external.current = some pid1 := hkept.selected sel1
          obtain rfl : tid = pid1 := Option.some.inj (cur0.symm.trans hcur0)
          exact (completeSyscall_pid1_ne_pending handled.2.1 handled.2.2 (noExec rfl) done call).elim
        · obtain ⟨handled, noExec⟩ := Pid1Phase.exit_kept inv0 mi0 cur0 f0 ph0 ran
          have hkept := handled.1.trans (Coverage.Kept.complete handled.2.1 handled.2.2 done)
          have hcur0 : s0.external.current = some pid1 := hkept.selected sel1
          obtain rfl : tid = pid1 := Option.some.inj (cur0.symm.trans hcur0)
          exact (completeSyscall_pid1_ne_pending handled.2.1 handled.2.2 (noExec rfl) done call).elim
        · exact (ChildCases.noExecPhase mi0 f0 ph0).elim
        · by_cases hpid : tid = pid1
          · subst hpid
            have hs := mi0.pid1Ctx.2 task0 f0
            rw [ph0] at hs
            exact hs.elim
          · obtain ⟨keptStart, readyStart⟩ := Pid1Phase.start_kept inv0 mi0 cur0 f0 ph0 ran0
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
            have hcur0 : s0.external.current = some pid1 := hkept.selected sel1
            exact (hpid (Option.some.inj (cur0.symm.trans hcur0))).elim
    | resume tid answers =>
      exact (resume_ne_pending_fork inv0 mi0 step call number).elim
    | network id event =>
      have v := Pid1View.network step
      have cur0 : s0.external.current = some pid1 := v.current.symm.trans sel1
      have found0 : s0.external.task? pid1 = some call.task := (v.task pid1).symm.trans found1
      obtain ⟨call0, _, _, hentry0⟩ := pendingSyscall_of_lookup cur0 found0 phase1
      have hnr0 : Engine.syscallNumber call0.entry.context = 57 := by
        rw [hentry0]; exact number
      exact network step (hentry0 ▸ ih inv0 mi0 pmi0 past call0 hnr0)
    | trigger id answers =>
      rw [VM.engine_trigger_unarmed id answers mi0.timers.unarmed] at step
      contradiction
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid =>
      obtain ⟨_, facts0⟩ := mi0.procs
      rw [reapExternal_rejected facts0.parents mi0.pid1.pid1Process] at step
      contradiction

/-- Exact statement of `ChildCases.forkPendingStatuses` from prefix `MachineInv` alone
(3 axioms, zero dependency on `FramesAt` or `LiveFramesStep`). -/
theorem forkPendingStatuses_of_prior {h s w} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pmi : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external Spec.Gate.pid1)
    (number : Engine.syscallNumber call.entry.context = 57) :
    ∃ input output inputPipe outputPipe,
      descriptorFile? s Spec.Gate.pid1 2 = some input ∧
      descriptorFile? s Spec.Gate.pid1 5 = some output ∧
      input.target = .pipe inputPipe ∧ input.status = 0 ∧
      output.target = .pipe outputPipe ∧ output.status = 1 := by
  change Pid1Cases.ForkDescriptors s
  apply forkPending_of_issue (R := fun s _ => Pid1Cases.ForkDescriptors s) (A := fun _ => True)
    (fun _ _ _ => trivial) ?_ ?_ inv mi pmi trivial call number
  · intro pre s w i u es _ _ _ machine active rip rax step c
    have fds := machine.fds.2.2.2 active rip rax
    have rf := Pid1Cases.run_frame machine step
    exact forkDescriptors_transport fds (Pid1Cases.run_slots_back machine step)
      rf.tables rf.opened c.task (pendingSyscall_lookup c).2.1
  · intro s u id event es entry step old
    have v := Pid1View.network step
    obtain ⟨i, o, a, p, hi, ho, hinT, hinS, houtT, houtS⟩ := old
    exact ⟨i, o, a, p,
      v.held_forth hi (fun st h => by rw [hinT] at h; cases h),
      v.held_forth ho (fun st h => by rw [houtT] at h; cases h),
      hinT, hinS, houtT, houtS⟩

end ProvableZdr.Gate.Proof.ForkHistory
