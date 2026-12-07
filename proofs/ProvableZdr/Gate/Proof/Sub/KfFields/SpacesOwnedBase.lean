import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

/-! # Every address space has an owner

`SpacesOwned k`: every address space of `k` is space zero or the space of a live non-init
task. It has the owner shape of `Fields.File7.ModelMappingOwned` without the inode-7 mapping
premise, and its one-step proofs (`SpacesOwned*.lean`) follow the `ModelOwned*` ones. A change
that keeps the space-table keys and the task table keeps the fact (`SpacesOwned.of_frame`). Only
fork, exec and exit release add or remove spaces or owners.

Together with `PageAlloc` (space zero and every non-init task's space below the cursor) it bounds
the resident pages of every space (`SpacesOwnedPages.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/-- Every address space is space zero or the space of a live non-init task. -/
def SpacesOwned (k : KernelData) : Prop :=
  ∀ sid sp, k.space? sid = some sp →
    sid = ⟨0⟩ ∨ ∃ tid t, tid ≠ pid1 ∧ k.task? tid = some t ∧ t.space = sid ∧ t.holdsResources = true

theorem SpacesOwned.of_frame {k u : KernelData} (old : SpacesOwned k)
    (keys : ∀ sid sp, u.space? sid = some sp → ∃ sp', k.space? sid = some sp')
    (tasks : u.tasks = k.tasks) : SpacesOwned u := by
  intro sid sp row
  obtain ⟨sp', was⟩ := keys sid sp row
  simpa only [KernelData.task?, tasks] using old sid sp' was

/-- A memory frame keeps the space-table keys and the task table. -/
theorem memory_owned {k u : KernelData} (frame : Procs.MemoryFrame k u) (old : SpacesOwned k) :
    SpacesOwned u := by
  cases frame with
  | update spaces backing time same =>
    refine old.of_frame (fun sid sp row => ?_) rfl
    have present : spaces.contains sid = true := by
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] at row
      exact Std.TreeMap.mem_iff_contains.mp (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [row]; rfl))
    rw [same] at present
    obtain ⟨sp', hit⟩ := Option.isSome_iff_exists.mp
      (Std.TreeMap.mem_iff_isSome_getElem?.mp (Std.TreeMap.mem_iff_contains.mpr present))
    exact ⟨sp', by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using hit⟩

theorem grows_memory {k u : KernelData} (growth : Grows k u) : Procs.MemoryFrame k u := by
  apply growth.induct_state (.refl k)
  intro g id st n region hit prior
  unfold StackGrowth.grow
  split
  · exact prior
  · exact prior.trans ((Procs.MemoryFrame.fresh ..).trans (.modifySpace ..))

theorem grows_owned {k u : KernelData} (growth : Grows k u) (old : SpacesOwned k) : SpacesOwned u :=
  memory_owned (grows_memory growth) old

theorem start_owned {k u : KernelData} (frame : KernelFrame.Start k u) (old : SpacesOwned k) : SpacesOwned u :=
  memory_owned frame.memory old

theorem owned_boot {b s} (loaded : sBoot installed gateElf b = some s) : SpacesOwned s.external := by
  obtain ⟨arg, config, choice, _, initial, _⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  intro sid sp row
  left
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ _)[sid]? = some sp at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · exact (Std.LawfulEqCmp.eq_of_compare (by assumption)).symm
  · contradiction

theorem owned_network {p s u sock event es} (old : SpacesOwned s.external)
    (step : Engine.step p s (.network sock event) = .next u es) : SpacesOwned u.external := by
  obtain ⟨tasks, spaces, _⟩ := network_child_tables step
  simpa only [SpacesOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old

/-- Once a releasing task stops holding its resources, its space survives only when another
live task still holds it. PID 1 provides the nonterminal witness for erasure. -/
theorem exitRelease_owned {k u : KernelData} {tid task work} (release : ExitRelease k u tid task work)
    (old : SpacesOwned k) (child : tid ≠ pid1) (was : k.task? tid = some task)
    (init : ∃ t, k.task? pid1 = some t ∧ t.space = ⟨0⟩ ∧ t.holdsResources = true) :
    SpacesOwned u := by
  obtain ⟨v, base, _, growth, baseEq, _, kept, erased⟩ := release
  have src := grows_owned growth old
  have lookup (id : Tid) : v.task? id = k.task? id := by simp only [KernelData.task?, growth.quiet.tasks]
  have passive (id : Tid) (other : id ≠ tid) : base.task? id = v.task? id := by
    subst base
    change (v.modifyTask tid _).task? id = v.task? id
    rw [task?_modifyTask, ite_eq_right (fun eq => other eq.symm)]
  obtain ⟨parent, parentAt, zero, live⟩ := init
  have parentRow : base.task? pid1 = some parent := (passive _ (Ne.symm child)).trans ((lookup _).trans parentAt)
  have parentLive : (pid1, parent) ∈ Released.live base := List.mem_filter.mpr
    ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr parentRow, live⟩
  have nonempty : (Released.live base).isEmpty = false := by
    cases xs : Released.live base with
    | nil => rw [xs] at parentLive; cases parentLive
    | cons => rfl
  intro sid sp space
  by_cases first : sid = ⟨0⟩
  · exact .inl first
  right
  have owner {id t} (row : base.task? id = some t) (held : t.holdsResources = true) (alloc : t.space = sid) :
      ∃ id t, id ≠ pid1 ∧ u.task? id = some t ∧ t.space = sid ∧ t.holdsResources = true := by
    refine ⟨id, t, ?_, by simpa only [KernelData.task?, kept.tasks] using row, alloc, held⟩
    rintro rfl
    cases Option.some.inj (row.symm.trans parentRow)
    exact first (alloc.symm.trans zero)
  by_cases same : sid = task.space
  · have remaining : (Released.live base).any (fun p => p.2.space == task.space) = true := by
      cases test : (Released.live base).any (fun p => p.2.space == task.space) with
      | true => rfl
      | false =>
        have gone := erased ⟨nonempty, test⟩
        rw [same, gone] at space
        contradiction
    obtain ⟨⟨id, t⟩, mem, share⟩ := List.any_eq_true.mp remaining
    obtain ⟨member, held⟩ := List.mem_filter.mp mem
    exact owner (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member) held ((beq_iff_eq.mp share).trans same.symm)
  · have atSource : v.space? sid = some sp := by
      simpa only [baseEq, KernelData.space?, KernelData.modifyTask] using kept.origin sid sp space
    rcases src sid sp atSource with head | ⟨id, t, _, row, alloc, held⟩
    · exact (first head).elim
    have other : id ≠ tid := by
      rintro rfl
      obtain rfl := Option.some.inj (row.symm.trans ((lookup _).trans was))
      exact same alloc.symm
    exact owner ((passive id other).trans row) held alloc

theorem release_step_owned {h s w u answers tid r es task work} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : SpacesOwned s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : SpacesOwned u.external := by
  obtain ⟨out, frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
  rw [completed_exit out done_]
  obtain ⟨parent, parentAt, _, alive, _⟩ := mi.pid1.pid1Process.task
  have different : tid ≠ pid1 := by
    rintro rfl
    obtain rfl := Option.some.inj (found.symm.trans parentAt)
    simp [Task.exitWork, phase] at alive
  exact exitRelease_owned frame old different found ⟨parent, parentAt,
    inv.endpoint.refined.machine.images.taskSpace parent parentAt, by simp [Task.holdsResources, alive]⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces
