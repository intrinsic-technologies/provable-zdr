import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.Fields.File7
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- In an init-only task domain there is no possible owner for an inode-7 mapping. -/
theorem ModelMappingOwned.noMappings {k : KernelData} (owned : ModelMappingOwned k)
    (init : OmitsModel k ⟨0⟩) (domain : ProcessDomain k none) : VM.NoFileMappings k 7 := by
  rintro ⟨sid, sp⟩ entry pair mem pg tag file
  have row : k.space? sid = some sp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry
  rcases owned sid sp row pair mem pg tag file with rfl | ⟨id, t, child, found, _, _⟩
  · exact init sp row pair mem pg tag file
  · have present := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
    rcases domain.task id present with same | impossible
    · exact child same
    · contradiction

end ProvableZdr.Gate.Proof.Fields.File7

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

theorem owned_boot {b s} (loaded : sBoot installed gateElf b = some s) : ModelMappingOwned s.external := by
  obtain ⟨arg, config, choice, _, initial, _⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  intro sid sp row pair inside pg tag file
  left
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ _)[sid]? = some sp at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · exact (Std.LawfulEqCmp.eq_of_compare (by assumption)).symm
  · contradiction

theorem owned_network {p s u sock event es} (old : ModelMappingOwned s.external)
    (step : Engine.step p s (.network sock event) = .next u es) : ModelMappingOwned u.external := by
  obtain ⟨tasks, spaces, _⟩ := network_child_tables step
  simpa only [ModelMappingOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old

/-- Once a releasing task stops holding its resources, a surviving non-init model
mapping has another live owner. PID 1 provides the nonterminal witness for erasure. -/
theorem ExitRelease.owned {k u : KernelData} {tid task work} (release : ExitRelease k u tid task work)
    (old : ModelMappingOwned k) (child : tid ≠ pid1) (was : k.task? tid = some task)
    (init : ∃ t, k.task? pid1 = some t ∧ t.space = ⟨0⟩ ∧ t.holdsResources = true) :
    ModelMappingOwned u := by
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
  intro sid sp space pair inside pg tag model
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
  · have atSource : v.space? sid = some sp := by simpa only [baseEq, KernelData.space?, KernelData.modifyTask] using kept.origin sid sp space
    rcases src sid sp atSource pair inside pg tag model with head | ⟨id, t, _, row, alloc, held⟩
    · exact (first head).elim
    have other : id ≠ tid := by
      rintro rfl
      obtain rfl := Option.some.inj (row.symm.trans ((lookup _).trans was))
      exact same alloc.symm
    exact owner ((passive id other).trans row) held alloc

/-- Completing an exit stage that returns `.exits` leaves exactly the handler kernel. -/
theorem completed_exit {s u : KernelState} {tid es platform} {r : Syscalls.Result}
    (out : r.outcome = Syscalls.Outcome.exits)
    (done_ : Engine.completeSyscall platform s tid r = .next u es) : u.external = r.kernel := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
  repeat' first | contradiction | (cases done_; rfl) | split at done_

/-- The source endpoint already supplies the distinguished task's address-space identity. -/
theorem release_step_owned {h s w u answers tid r es task work} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ModelMappingOwned s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ModelMappingOwned u.external := by
  obtain ⟨out, frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
  rw [completed_exit out done_]
  obtain ⟨parent, parentAt, _, alive, _⟩ := mi.pid1.pid1Process.task
  have different : tid ≠ pid1 := by
    rintro rfl
    obtain rfl := Option.some.inj (found.symm.trans parentAt)
    simp [Task.exitWork, phase] at alive
  exact frame.owned old different found ⟨parent, parentAt, inv.endpoint.refined.machine.images.taskSpace parent parentAt,
    by simp [Task.holdsResources, alive]⟩

end ProvableZdr.Gate.Proof.KernelFrame
