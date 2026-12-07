import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyBase

/-! # Retried transfers: SIGPIPE to the caller

A pipe write without a reader, and a VSOCK send after shutdown, send `SIGPIPE` to the caller
(`Tkill.send (← getCurrent) (← getCurrentTask) SIGPIPE SI_USER`). The signal is dropped or queued
on the caller's row, or its default action kills the caller's group. The caller is its process's
only thread and PID 1 is another process, so the group exit only commits the caller to
`.exiting` (`lone_exit`); PID 1 itself cannot take this path (`Exit.checkInitExit`). -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

namespace BodyWalk

theorem members_of_solo {k : KernelData} {tid : Tid} {t : Task} (found : k.task? tid = some t)
    (solo : ∀ id x, k.task? id = some x → x.process = t.process → id = tid) :
    k.threadsInOrder t.process = [(tid, t)] := by
  let bs := k.tasks.toList.filter fun (p : Tid × Task) => p.2.process == t.process
  have own : (tid, t) ∈ bs := List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
    beq_self_eq_true _⟩
  have only : ∀ p ∈ bs, p = (tid, t) := by
    rintro ⟨id, x⟩ hit
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp hit
    have row : k.task? id = some x := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    obtain rfl : id = tid := solo id x row (beq_iff_eq.mp grouped)
    exact congrArg (fun y => (id, y)) (Option.some.inj (row.symm.trans found))
  have distinct : bs.Pairwise (fun a b => compare a.1 b.1 ≠ .eq) :=
    k.tasks.distinct_keys_toList.filter _
  have single : bs = [(tid, t)] := by
    cases eq : bs with
    | nil => rw [eq] at own; cases own
    | cons p ps =>
      have one := only p (eq ▸ List.mem_cons_self ..)
      cases ps with
      | nil => rw [one]
      | cons x xs =>
        have two := only x (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [eq, one, two] at distinct
        exact ((List.pairwise_cons.mp distinct).1 _ (List.mem_cons_self ..) (by simp)).elim
  change bs.mergeSort _ = _
  simp [single]

/-- The group exit of a lone thread in its syscall: only its row and its group's exit status change. -/
theorem lone_exit {k : KernelData} {tid : Tid} {t : Task} {entry : SyscallEntry} (found : k.task? tid = some t)
    (phase : t.phase = .syscall entry) (members : k.threadsInOrder t.process = [(tid, t)]) (proc : Process)
    (st : ExitStatus) :
    let u := VM.startGroupExitMembers k t.process proc st (k.threadsInOrder t.process)
    let work : Task.ExitWork := ⟨proc.groupExit.getD st, .cleanup, none, none, false⟩
    u.task? tid = some (Rseq.clear {t with phase := .exiting work, pendingSignals := []}) ∧
    (∀ id, id ≠ tid → u.task? id = k.task? id) ∧
    (∀ pid p', u.process? pid = some p' → ∃ p, k.process? pid = some p ∧ p'.sharedPending = p.sharedPending) ∧
    u.spaces = k.spaces ∧ u.fileSystem = k.fileSystem ∧ u.nextPidIdentity = k.nextPidIdentity ∧
    u.fileTables = k.fileTables ∧ u.sockets = k.sockets ∧ u.openFiles = k.openFiles ∧ u.pipes = k.pipes ∧
    u.hostFacts = k.hostFacts := by
  intro u work
  let status := proc.groupExit.getD st
  let prepared : KernelData := {k with pendingExecs := k.pendingExecs.filter fun x _ =>
    !((k.task? x).any fun (a : Task) => a.process == t.process)}
  let g := prepared.modifyProcess t.process fun p => {p with groupExit := some status}
  let f := fun (x : Task) => Rseq.clear {x with phase := .exiting work, pendingSignals := []}
  let m := g.modifyTask tid f
  have same := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := g) (task := t) (t := tid) (member := t) (show g.threadsInOrder t.process = _ from members)
    (~~~t.blockedSignals)
  have eq : u = {(if !m.onlyLiveThread tid t.process then m else
      m.modifyProcess t.process (fun p => {p with groupExit := p.groupExit <|> some status})) with current := none} := by
    change VM.startGroupExitMembers k t.process proc st (k.threadsInOrder t.process) = _
    rw [members]
    change {Exit.beginThread g tid t status false with current := none} = _
    simp only [Exit.beginThread, Task.exitWork, phase, same, Task.heldWait, Option.isSome_none, Bool.false_eq_true,
      ite_false, Id.run, pure]
    rfl
  have mt : m.task? tid = some (f t) := by
    change (g.modifyTask tid f).task? tid = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change (k.task? tid).map f = _
    rw [found]; rfl
  have mo : ∀ id, id ≠ tid → m.task? id = k.task? id := fun id ne => by
    change (g.modifyTask tid f).task? id = _
    rw [task?_modifyTask, ite_eq_right (Ne.symm ne)]; rfl
  have mg := groups_modifyProcess (k := prepared) t.process (fun p => {p with groupExit := some status}) (fun _ => rfl)
  generalize hv : (if !m.onlyLiveThread tid t.process then m else
      m.modifyProcess t.process (fun p => {p with groupExit := p.groupExit <|> some status})) = v at eq
  have cases_v : v = m ∨ v = m.modifyProcess t.process (fun p => {p with groupExit := p.groupExit <|> some status}) := by
    rw [← hv]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [eq]
  rcases cases_v with rfl | rfl
  · exact ⟨mt, mo, fun pid p' h => mg pid p' h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨mt, mo, fun pid p' h => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨p1, h1, e1⟩ := groups_modifyProcess (k := m) t.process
      (fun p => {p with groupExit := p.groupExit <|> some status}) (fun _ => rfl) pid p' h
    obtain ⟨p0, h0, e0⟩ := mg pid p1 h1
    exact ⟨p0, h0, e1.trans e0⟩

section
variable {g : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}

/-- `SIGPIPE` to the caller: dropped or queued, the body continues with `.returns`; fatal (a child
only), it continues from the exiting caller with `.exits`. -/
theorem Ends.sigpipe {f : Outcome → SysM Outcome}
    (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid)
    (rest : ∀ v, Ends g tid task entry (running tid entry) (f (.returns v)))
    (dead : tid ≠ pid1 → Ends g tid task entry (exited tid) (f .exits)) :
    Ends g tid task entry (running tid entry)
      (getCurrent >>= fun a => getCurrentTask >>= fun b => Tkill.send a b Signal.SIGPIPE Signal.SI_USER >>= f) := by
  intro c out next h ran0
  obtain ⟨a, c1, r1, ran1⟩ := run_bind_ok ran0
  obtain ⟨e1, ca⟩ := run_getCurrent r1
  rw [e1] at ran1
  obtain ⟨b, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨e2, cb⟩ := run_getCurrentTask r2
  rw [e2] at ran2
  obtain ⟨sent, c3, r3, ran⟩ := run_bind_ok ran2
  obtain ⟨new, row, p, s, r, sig, cur, ph⟩ := h.self
  have ai : a = tid := Option.some.inj (ca.symm.trans cur)
  have bn : b = new := by
    simp only [KernelData.currentTask?, cur, Option.bind_some, row] at cb
    exact (Option.some.inj cb).symm
  rw [ai, bn] at r3
  have ready := ((Walk.Ends.signal h.ready tid new Signal.SIGPIPE Signal.SI_USER (.refl _) r3).1).ready h.ready
  unfold Tkill.send at r3
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok r3
  have km : mid.kernel = c.kernel := io_prepare_kernel (Or.inl rfl) tid new Signal.SI_USER c mid delivery prep
  have m : St g tid task (running tid entry) mid.kernel := by rw [km]; exact h
  have rowm : mid.kernel.task? tid = some new := by rw [km]; exact row
  have curm : mid.kernel.current = some tid := by rw [km]; exact cur
  cases delivery with
  | dropped v =>
    cases tail
    exact rest v m ran
  | queued info =>
    have num := prepare_queued_number prep
    obtain ⟨_, c4, queue, fin⟩ := run_bind_ok tail
    cases fin
    cases queue
    refine rest 0 ⟨m.edit.trans (Edit.modifyTask _ _), ready, m.vsock, ?_⟩ ran
    refine ⟨{new with pendingSignals := new.pendingSignals ++ [info]}, ?_, p, s, r, ?_, curm, ph⟩
    · rw [task?_modifyTask, ite_eq_left rfl, rowm]; rfl
    · intro i hi
      rcases List.mem_append.mp hi with h1 | h1
      · exact sig i h1
      · right; rw [List.mem_singleton.mp h1]; exact num
  | fatal =>
    obtain ⟨caller, c4, gt, body⟩ := run_bind_ok tail
    obtain ⟨e4, cc⟩ := run_getCurrentTask gt
    rw [e4] at body
    have callerEq : caller = new := by
      simp only [KernelData.currentTask?, curm, Option.bind_some, rowm] at cc
      exact (Option.some.inj cc).symm
    rw [callerEq] at body
    change (Exit.fatal new.process _).run mid = _ at body
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp m.ready.init
    by_cases same : new.process = .namespaceInit
    · rw [same] at body
      unfold Exit.fatal at body
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, m.ready.root] at body
      contradiction
    have child : tid ≠ pid1 := by
      intro e
      rw [e] at rowm
      rw [rowm] at hit
      cases hit
      exact same group
    have ok : new.process.requireNotGlobalInit mid.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, same]
    cases hp : mid.kernel.process? new.process with
    | none =>
      unfold Exit.fatal at body
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
        StateT.run_pure, Files.commit_group_eq, hp] at body
      contradiction
    | some proc =>
      have peer := ChildKept.fewer_threads hit (fun eq => same (eq.symm.trans group))
      rw [fatal_run_with_peer _ hp (Nat.ne_of_lt peer) ok] at body
      cases body
      have soloM : ∀ id x, mid.kernel.task? id = some x → x.process = new.process → id = tid := by
        intro id x hx px
        by_cases e : id = tid
        · exact e
        · exact solo id x (by rw [← m.edit.others id e]; exact hx) (px.trans p)
      have members := members_of_solo rowm soloM
      obtain ⟨trow, tothers, tgroups, tspaces, tfs, tident, ttables, tsockets, tfiles, tpipes, _⟩ :=
        lone_exit rowm ph members proc (.killed Signal.SIGPIPE false)
      refine dead child ⟨m.edit.trans (Edit.of_fields tgroups tothers tspaces tfs tident ttables tsockets tfiles tpipes),
        ready, fun id sk got => m.vsock id sk (by simpa only [KernelData.socket?, tsockets] using got), ?_⟩ ran
      refine ⟨_, trow, p, s, r, ?_, ?_⟩
      · intro i hi
        simp [Rseq.clear] at hi
      · exact ⟨child, _, rfl, rfl, rfl⟩

end

end BodyWalk
end ProvableZdr.Gate.Proof.Sub.IoRetry
