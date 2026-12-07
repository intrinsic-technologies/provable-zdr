import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.IdMaps
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory

/-! # The caller of `setresuid`/`setresgid` (lean-x86 gaps)

Only a pre-exec child calls 117 or 119: PID 1's saved calls have its own numbers
(`Pid1Ctx.pending`'s `allowed`), and the engine's turn is not a reply here (`engineTurn = false`). The
child is the outstanding fork child (`Procs.Facts`'s domain holds only PID 1 and it), so it is the
only thread of its process, and its process has a live leader (`exitedLeader = none`). Its queues
hold only PID 1's `Info.unqueued SIGKILL` (`InvariantExtra.childQueues`). No other task can be
charged to a new nonzero user: the only other task is PID 1, whose real user ID stays 0
(`Credentials.initCred`), and neither process has an exited leader. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

private theorem sameGroup {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

/-- PID 1's row keeps the initial credentials (`Pid1Credentials.of_prefix`, for the row). -/
private theorem pid1_row {h s w} (inv : Invariant installed h s w) (archive : ∀ e ∈ h, MachineInv e.before) :
    (s.external.task? pid1).map Task.credentials = some Credentials.initCred := by
  have edges : ∀ e ∈ h, (e.before.external.task? pid1).map Task.credentials = some Credentials.initCred →
      Sub.KfFields.Pid1Credentials.Kept e.before.external e.after.external := by
    intro edge member row
    obtain ⟨idx,atIdx⟩ := List.getElem?_of_mem member
    obtain ⟨_,prior⟩ := inv.prefix idx edge atIdx
    exact Sub.KfFields.Pid1Credentials.step prior (archive edge member)
      (ProvableZdr.Gate.Proof.reached_edge_step inv.reached member) row
  have reached := inv.reached
  clear archive inv
  induction reached with
  | boot ok loaded =>
    obtain ⟨t,found,creds⟩ := (Boot.loaded_open_environment loaded).2.2
    simp [found,creds]
  | @snoc h s d u es prev edgeStep ih =>
    have before := ih fun e member => edges e (List.mem_append_left _ member)
    exact (edges ⟨s,d,u,es⟩ (by simp) before).trans before

/-- A count that no entry increments stays at its start. -/
private theorem foldl_count {α : Type} (l : List α) (g : α → Bool) (none : ∀ x ∈ l, g x = false) (n : Nat) :
    l.foldl (fun c x => if g x then c + 1 else c) n = n := by
  induction l generalizing n with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, none x List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact ih (fun y m => none y (List.mem_cons_of_mem _ m)) n

theorem setresAlone {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    {kind : Setresid.Kind} (nr : Engine.syscallNumber call.entry.context = ChildTrack.setresNumber kind) :
    SetresAlone s.external tid call.task := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := src.machine.pid1Ctx.pending found phase
    have allowed := regs.1.allowed
    rw [nr] at allowed
    cases kind
    · exact (by decide : (117 : Nat) ∉ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]) allowed
    · exact (by decide : (119 : Nat) ∉ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]) allowed
  have gate : childExecutable s tid ≠ some 4 := by
    intro four
    unfold childExecutable at four
    have engine : engineTurn s (.reply answers) = true := by
      unfold engineTurn actor
      rw [cur]
      simp [four, bne_iff_ne, child]
    rw [engine] at turn
    cases turn
  have alive : call.task.exitWork = none := by rw [Task.exitWork, phase]
  obtain ⟨outstanding, facts⟩ := src.machine.procs
  have member : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have tracked : outstanding = some tid := by
    rcases facts.domain.task tid member with root | same
    · exact (child root).elim
    · exact same.symm
  subst outstanding
  have own : call.task.process = tid.toProcessId := facts.leaders tid call.task found
  -- The caller's process is live (`tasksValid`) and its leader is the caller (`processesValid`).
  have tasks := facts.tasks
  simp only [KernelData.tasksValid, Bool.and_eq_true] at tasks
  have validTask := List.all_eq_true.mp tasks.2 (tid, call.task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at validTask
  obtain ⟨p, group, _⟩ := (Option.any_eq_true _ _).mp validTask.1.1.1.1.1.2
  have groups := facts.groups
  simp only [KernelData.processesValid, Bool.and_eq_true] at groups
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨sameGroup⟩
  have validGroup := List.all_eq_true.mp groups.2 (call.task.process, p)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr group)
  simp only [Bool.and_eq_true] at validGroup
  have leader : p.exitedLeader = none := by
    have actual : s.external.task? call.task.process.leaderTid = some call.task := by rw [own]; exact found
    have check := validGroup.1.1.2
    simp only [actual, Bool.and_eq_true, Option.isNone_iff_eq_none] at check
    exact check.2
  have solo : s.external.onlyThread tid call.task.process = true := by
    unfold KernelData.onlyThread
    apply List.all_eq_true.mpr
    rintro ⟨other, task⟩ listed
    have row : s.external.task? other = some task := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have mem : other ∈ s.external.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
    rcases facts.domain.task other mem with rfl | same
    · have lead := facts.leaders pid1 task row
      simp only [lead, own, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      right
      intro eq
      exact child (congrArg ProcessId.leaderTid eq).symm
    · cases Option.some.inj same
      simp
  have pid1Row := pid1_row inv src.prefixMachine
  have pid1Uid : ∀ t, s.external.task? pid1 = some t → t.credentials.uid = 0 := by
    intro t at1
    rw [at1, Option.map_some] at pid1Row
    exact (congrArg Credentials.uid (Option.some.inj pid1Row)).trans rfl
  obtain ⟨uidMap, _⟩ := idMaps inv src
  refine ⟨solo, p, group, leader, src.extra.childQueues.unqueued child gate found alive group, ?_⟩
  intro uid
  by_cases root : uid = 0
  · subst uid
    have clear : Setresid.limitFlag s.external 0 = .clear := by
      have same : ((Recorded.known IdMap.initial).toOption == some IdMap.initial) = true := by decide
      simp [Setresid.limitFlag, uidMap, same]
    simp [clear]
  · have others : s.external.othersMayExceedProcessLimit tid p uid = false := by
      unfold KernelData.othersMayExceedProcessLimit
      have counted : s.external.tasks.foldl (fun n other task =>
          if other != tid && task.credentials.uid == uid then n + 1 else n) 0 = 0 := by
        rw [Std.TreeMap.foldl_eq_foldl_toList]
        apply foldl_count
        rintro ⟨other, task⟩ listed
        have row : s.external.task? other = some task := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
        have mem : other ∈ s.external.tasks :=
          Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
        rcases facts.domain.task other mem with rfl | same
        · simp only [pid1Uid task row, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact .inr (Ne.symm root)
        · cases Option.some.inj same
          simp
      -- Each process's leader is live: PID 1 leads namespace init, the caller leads its own.
      have exited : ∀ pid q, s.external.process? pid = some q → q.exitedLeader = none := by
        intro pid q at1
        have valid := List.all_eq_true.mp groups.2 (pid, q)
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr at1)
        simp only [Bool.and_eq_true] at valid
        have check := valid.1.1.2
        have mem : pid ∈ s.external.processes :=
          Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some at1)
        obtain ⟨t, live⟩ : ∃ t, s.external.task? pid.leaderTid = some t := by
          rcases facts.domain.group pid mem with rfl | same
          · cases at1 : s.external.task? pid1 with
            | none => rw [at1] at pid1Row; cases pid1Row
            | some t1 => first | exact ⟨t1, rfl⟩ | exact ⟨t1, at1⟩
          · cases Option.some.inj same
            exact ⟨call.task, found⟩
        simp only [live, Bool.and_eq_true, Option.isNone_iff_eq_none] at check
        exact check.2
      have leaders : s.external.processes.foldl (fun n _ process =>
          if process.exitedLeader.any (·.credentials.uid == uid) then n + 1 else n) 0 = 0 := by
        rw [Std.TreeMap.foldl_eq_foldl_toList]
        apply foldl_count
        rintro ⟨pid, q⟩ listed
        simp only [exited pid q (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed), Option.any_none]
      simp only [counted, leaders, bne_self_eq_false, Bool.false_and]
    simp [others]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
