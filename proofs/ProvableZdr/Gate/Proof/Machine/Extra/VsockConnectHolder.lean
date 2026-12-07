import ProvableZdr.Gate.Proof.Machine.Pid1Frame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.MachineProcsForkTables
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.Machine.Pid1Init

namespace ProvableZdr.Gate.Proof

open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace VsockConnect

def Holds (k : KernelData) (id : Tid) (file : OpenFileId) : Prop :=
  ∃ t, k.task? id = some t ∧ t.heldWait = some (.socket (.vsock (.connect file)))

/-- Each held connect in the target comes from the same task in the source.
The wait can be held by a blocked task or by a task going through exit. -/
def Kept (k u : KernelData) : Prop := ∀ id file, Holds u id file → Holds k id file

theorem Kept.refl (k : KernelData) : Kept k k := fun _ _ h => h

theorem Kept.trans {k m u : KernelData} (one : Kept k m) (two : Kept m u) : Kept k u :=
  fun id f held => one id f (two id f held)

theorem Kept.tables {k u : KernelData} (same : u.tasks = k.tasks) : Kept k u := by
  rintro id f ⟨t,hit,held⟩
  exact ⟨t,by simpa only [KernelData.task?,same] using hit,held⟩

theorem Kept.set {k : KernelData} {tid t}
    (atId : ∀ f, t.heldWait = some (.socket (.vsock (.connect f))) → Holds k tid f) :
    Kept k (k.setTask tid t) := by
  rintro id f ⟨a,hit,held⟩
  rw [task?_setTask] at hit
  split at hit
  · rename_i same; subst id; cases hit; exact atId f held
  · exact ⟨a,hit,held⟩

theorem Kept.modify {base k : KernelData} (prev : Kept base k) (id : Tid) (edit : Task → Task)
    (row : ∀ old f, k.task? id = some old → (edit old).heldWait = some (.socket (.vsock (.connect f))) →
      Holds base id f) : Kept base (k.modifyTask id edit) := by
  rintro who f ⟨t,hit,held⟩
  rw [task?_modifyTask] at hit
  split at hit
  · rename_i eq; subst who
    obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact row old f was held
  · exact prev _ _ ⟨t,hit,held⟩

theorem Kept.beginThread {base k : KernelData} {id t} (prev : Kept base k)
    (snapshot : ∀ f, t.heldWait = some (.socket (.vsock (.connect f))) → Holds base id f)
    (status : ExitStatus) (exiting : Bool) : Kept base (Exit.beginThread k id t status exiting) := by
  have retarget := Procs.retarget_invariant (Kept base)
    (fun _ tid kept => kept.modify tid _ (fun old f hit held => kept _ _ ⟨old,hit,held⟩))
    k id t (~~~t.blockedSignals) prev
  let store := match t.phase with | .starting _ addr => some addr | _ => none
  let work : Task.ExitWork := ⟨status,.cleanup,store,t.heldWait,exiting⟩
  let retiring := fun task : Task => Rseq.clear {task with phase := .exiting work,pendingSignals := []}
  have marked : Kept base ((k.retargetSignals id t (~~~t.blockedSignals)).modifyTask id retiring) :=
    retarget.modify id retiring (fun _ f _ held => snapshot f held)
  unfold Exit.beginThread
  dsimp only [Id.run, pure]
  split
  · exact prev
  · let mid := (k.retargetSignals id t (~~~t.blockedSignals)).modifyTask id retiring
    change Kept base (if !mid.onlyLiveThread id t.process then mid else mid.modifyProcess t.process _)
    split
    · exact marked
    · exact marked.trans (Kept.tables rfl)

theorem Kept.groupExit (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus) :
    Kept k (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  unfold VM.startGroupExitMembers
  dsimp only
  apply Kept.trans _ (Kept.tables (by rfl))
  apply List.foldlRecOn (motive := Kept k)
  · exact Kept.tables rfl
  · rintro v hv ⟨id,t⟩ mem
    unfold KernelData.threadsInOrder at mem
    rw [List.mem_mergeSort,List.mem_filter] at mem
    exact hv.beginThread (fun _ held => ⟨t,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1,held⟩) _ _

/-- Reaping retires an exact child wait and otherwise preserves the task's
held wait, including the wait stored by an exiting task. -/
theorem Kept.reap (k : KernelData) (pid : ProcessId) : Kept k (k.reapProcess pid) := by
  rintro id f ⟨t,hit,held⟩
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
  obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨old,was,?_⟩
  split at held
  · split at held
    · cases held
    · exact held
  · exact held

theorem Kept.runEdits {k u : KernelData} (edits : KernelFrame.RunEdits k u) : Kept k u := by
  induction edits with
  | generated frame =>
    obtain ⟨back, rfl | ⟨id, t, trap, _, row, _, rfl⟩⟩ := frame.changes
    · exact Kept.tables rfl
    · exact (Kept.tables rfl).trans (Kept.set (fun _ held => by cases held))
  | repair ok =>
    unfold Attempt.repairWrite? at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, copy, rfl⟩ := ok
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
    exact (Kept.tables rfl).modify _ _ (fun _ _ _ held => by cases held)
  | growth ok =>
    obtain ⟨_, _, t, start, n, perm, kind, _, _, rfl⟩ := growStack?_eq_some ok
    apply Kept.modify _ _ _ (fun _ _ _ held => by cases held)
    unfold StackGrowth.grow
    split <;> exact Kept.tables rfl
  | syscall caller entry => exact Kept.set (fun _ held => by cases held)
  | groupExit signal _ _ => exact Kept.groupExit _ _ _ _
  | trans _ _ first last => exact first.trans last

theorem Kept.run {s u i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es) :
    Kept s.external u.external := Kept.runEdits (KernelFrame.run_edits mi step)

/-- The overlap check examines held waits on every task before a new connect blocks. -/
theorem connect_excludes_old {c last : Context} {file id sock state bytes nb}
    (blocked : (Socket.Vsock.connect file id sock state bytes nb).run c = .ok (.blocked,last)) :
    ∀ tid, ¬ Holds c.kernel tid file := by
  rintro tid ⟨t,row,held⟩
  have busy : c.kernel.tasks.toList.any (fun row => row.2.heldWait == some (.socket (.vsock (.connect file)))) := by
    exact List.any_eq_true.mpr ⟨(tid,t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, by simp [held]⟩
  by_cases shut : (sock.shutdown.read || sock.shutdown.write) = true <;>
    cases state <;>
    simp [Socket.Vsock.connect, shut, get, getThe, MonadStateOf.get, StateT.get, bind,
      StateT.bind, pure, StateT.pure, StateT.run, Except.bind, Except.pure, busy] at blocked
  all_goals split at blocked <;> first | contradiction | simpa [StateT.pure, pure, Except.pure] using blocked

theorem Kept.fork {k u owner id parent child group born}
    (fork : Procs.ForkRows k u owner id parent child group born) : Kept k u := by
  obtain ⟨ctx, parked⟩ := fork.parked
  -- The caller's row is settled first (`forkSettled` keeps its phase and so its held wait).
  apply Kept.trans (m := k.modifyTask owner forkSettled)
  · rintro q f ⟨t, hit, held⟩
    rw [Procs.task?_modifyTask] at hit
    split at hit
    · obtain ⟨v, row, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨v, row, held⟩
    · exact ⟨t, hit, held⟩
  apply Kept.trans (u := u) (m := (k.modifyTask owner forkSettled).setTask id child) _
    (Kept.tables fork.tasks)
  apply Kept.set
  intro f held
  simp [Task.heldWait, parked] at held

theorem Kept.network {s u id ev es} (step : Engine.step P s (.network id ev) = .next u es) :
    Kept s.external u.external := Kept.tables (Pid1View.network step).tasks


end VsockConnect

/-- At most one task holds a connect to an open file at any instant. -/
def VsockConnectHolderUnique (k : KernelData) : Prop :=
  ∀ file i j, VsockConnect.Holds k i file → VsockConnect.Holds k j file → i = j

theorem VsockConnectHolderUnique.of_kept {k u : KernelData} (one : VsockConnectHolderUnique k)
    (kept : VsockConnect.Kept k u) : VsockConnectHolderUnique u :=
  fun file i j a b => one file i j (kept _ _ a) (kept _ _ b)

theorem VsockConnectHolderUnique.other {k : KernelData} {tid t e file j b}
    (one : VsockConnectHolderUnique k) (row : k.task? tid = some t)
    (wait : t.phase = .blocked e (.socket (.vsock (.connect file))))
    (other : j ≠ tid) (found : k.task? j = some b) :
    b.heldWait ≠ some (.socket (.vsock (.connect file))) := by
  intro held
  exact other (one _ _ _ ⟨b,found,held⟩ ⟨t,row,by simp [Task.heldWait,wait]⟩)

theorem VsockConnectHolderUnique.boot {b s} (loaded : sBoot installed gateElf b = some s) :
    VsockConnectHolderUnique s.external := by
  rintro _ i j ⟨t,row,_⟩ ⟨v,other,_⟩
  exact ((ProcessDomain.boot loaded).onlyTask i t row).trans ((ProcessDomain.boot loaded).onlyTask j v other).symm

end ProvableZdr.Gate.Proof
