import ProvableZdr.Gate.Proof.Machine.Cut.LowPages
import ProvableZdr.Gate.Proof.Machine.Cut.LowResumeWalk

/-! # `LowAbsent` across an accepted resume

A resume runs the retry body under `growingStacks`: each `.grewStack` error of the body grows a
stack at the boundary mapping and reruns it, and the accepted run ends with the driver sweep.
The walk of `AvoidRel.resume` (`Machine/PrefixResume.lean`) gives, from `PrefixData`, a
`ValidGrowthTarget` for every growth (PID 1's growths are in its stack region over unmapped pages)
and `Space0Layout` for the accepted body (`LowWalk.withDriverRelease_ok`).

* `Floor0`: PID 1's space `⟨0⟩` has no page entry on `[1, lowTop)` and the image floor at `lowTop`.
* `above_of_target`: a valid growth of space `⟨0⟩` with a boundary mapping starts above `lowTop`
  (below it the boundary page would have no entry; at it the floor page would grow down; across it
  the floor page would be unmapped), so it keeps `Floor0` (`floor0_grow`, the tail of
  `LowFloor.grow_outcome`).
* The accepted body keeps the presence of every page entry of space `⟨0⟩`, hence `LowAbsent`. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs

namespace LowResume

set_option quotPrecheck false in
local notation "GrewStep" =>
  privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
    ProvableZdr.Gate.Proof.PrefixResume.withDriverRelease_grew

/-- PID 1's space `⟨0⟩` has no page entry on `[1, lowTop)` and its floor at `lowTop`. -/
def Floor0 (k : KernelData) : Prop :=
  ∀ sp, k.space? ⟨0⟩ = some sp → (∀ p, 1 ≤ p → p < lowTop → sp.pages[p]? = none) ∧
    FloorAt sp lowTop

theorem floor0_of {k : KernelData} (pk : PrefixData k) (ready : Files.DeliveryReady k)
    (old : LowFloor k) : Floor0 k := by
  intro sp vm
  cases found : k.task? pid1 with
  | none =>
    have init := ready.init
    rw [found] at init
    cases init
  | some t =>
    have vm' : k.space? t.space = some sp := by rw [pk.bssValid.pid1Space t found]; exact vm
    exact ⟨old.1 t sp found vm', old.2 t sp found vm'⟩

theorem low_of_floor0 {k u : KernelData} (pk : PrefixData k) (pk' : PrefixData u)
    (lay : Space0Layout k u) (old : Floor0 k) : LowAbsent u := by
  intro t sp found vm p lo hi
  rw [pk'.bssValid.pid1Space t found] at vm
  obtain ⟨sp0, _, _, vm0, _⟩ := pk.bssValid.bssMapping 0x408000 (by decide)
  obtain ⟨sp1, vm1, _, pages⟩ := lay sp0 vm0
  rw [vm] at vm1
  cases vm1
  have same := pages p
  rw [(old sp0 vm0).1 p lo hi] at same
  cases entry : sp.pages[p]? with
  | none => rfl
  | some _ => rw [entry] at same; cases same

/-- A valid growth of space `⟨0⟩` whose boundary page `start + count` is mapped starts above the
image floor `lowTop`. -/
theorem above_of_target {k : KernelData} {space : AddressSpace} {r : AddressSpace.Region}
    {start count : Nat} {stack : AddressSpace.Mapping}
    (vm : k.space? ⟨0⟩ = some space) (low : ∀ p, 1 ≤ p → p < lowTop → space.pages[p]? = none)
    (floor : FloorAt space lowTop) (pos : 0 < count) (own : VM.Owns space (start + count) r)
    (down : r.growsDown = true)
    (absent : ∀ p, start ≤ p → p < start + count → space.mapping? p = none)
    (hmap : k.mappingAt? ⟨0⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    lowTop < start := by
  obtain ⟨m, mapped, mdown⟩ := floor
  apply Nat.lt_of_not_le
  intro le
  by_cases inside : lowTop < start + count
  · rw [absent lowTop le inside] at mapped
    cases mapped
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt inside) with lt | eq
    · unfold KernelData.mappingAt? at hmap
      rw [vm, Option.bind_some] at hmap
      unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmap
      rw [Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize),
        Std.TreeMap.get?_eq_getElem?, low (start + count) (by omega) lt] at hmap
      cases hmap
    · rw [← eq] at mapped
      unfold AddressSpace.mapping? at mapped
      rw [VM.region?_of_owns own (Nat.le_refl _) (by have := own.2.1; omega)] at mapped
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at mapped
      obtain ⟨d, _, ⟨p', rg'⟩, hpair, rfl⟩ := mapped
      cases hpair
      simp [AddressSpace.Region.mapping, down] at mdown

/-- A valid growth with a boundary mapping keeps `Floor0`: a peer space's growth leaves space
`⟨0⟩`, and a growth of space `⟨0⟩` starts above `lowTop` and keeps the mapping below its start. -/
theorem floor0_grow {k : KernelData} {sp start count : Nat} {stack : AddressSpace.Mapping}
    (old : Floor0 k) (target : ValidGrowthTarget k sp start count)
    (hmap : k.mappingAt? ⟨sp⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    Floor0 (StackGrowth.grow k ⟨sp⟩ start count stack.permissions stack.kind) := by
  rcases target with peer | ⟨rfl, pos, space, r, vm, own, _, down, _, _, absent⟩
  · intro sp' vm'
    rw [LowFloor.grow_peer k peer] at vm'
    exact old sp' vm'
  · obtain ⟨low0, floor0⟩ := old space vm
    have above := above_of_target vm low0 floor0 pos own down absent hmap
    obtain ⟨grown, hg, pages⟩ :=
      VM.stackGrowth_pages k ⟨0⟩ space vm start count stack.permissions stack.kind
    obtain ⟨grown', hg', kept⟩ :=
      LowGrowth.grow_mapping_below k ⟨0⟩ space vm start count stack.permissions stack.kind above
    rw [hg] at hg'
    cases hg'
    intro sp' vm'
    rw [hg] at vm'
    cases vm'
    refine ⟨fun p lo hi => ?_, ?_⟩
    · rw [pages]
      unfold AddressSpace.mapPages
      by_cases hc : count = 0
      · rw [VM.mapRegion_zero _ _ _ _ hc]
        exact low0 p lo hi
      · rw [VM.mapRegion_pages _ _ _ _ hc, if_neg (fun h => absurd h.1 (by omega))]
        exact low0 p lo hi
    · obtain ⟨m, mapped, mdown⟩ := floor0
      exact ⟨m, kept.trans mapped, mdown⟩

section
open LinuxUser.Syscalls

/-- An accepted resume keeps `LowAbsent`, given the resume walk's source facts (`PrefixData` and
the wait's write bounds) and the image floor. -/
theorem of_source {Q : Nat → Prop} {s u : KernelState} {tid : Tid} {answers es}
    (pk : PrefixData s.external) (mi : MachineInv s) (floor : ImageFloor s.external)
    (disj : ∀ task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q tid wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    LowStep s.external u.external := by
  intro low
  have ready : Files.DeliveryReady s.external :=
    Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have quiet : ∀ task, tid = pid1 → s.external.task? pid1 = some task →
      task.signalPending = false :=
    fun _ _ found => mi.pid1.pid1Quiet.not_pending found
  have start : Floor0 s.external := floor0_of pk ready ⟨low, floor⟩
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  dsimp only
  rw [kernel]
  unfold Syscalls.resume at body
  let initCtx : Context := { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P }
  have pk0 : PrefixData initCtx.kernel := pk
  have ready0 : Files.DeliveryReady initCtx.kernel := ready
  have quiet0 : ∀ task, tid = pid1 → initCtx.kernel.task? pid1 = some task →
      task.signalPending = false := quiet
  have disj0 : ∀ task entry wait, initCtx.kernel.task? tid = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q tid wait := disj
  have floor0 : Floor0 initCtx.kernel := start
  change LowAbsent last.kernel
  change (growingStacks (withDriverReleaseOnCompletion tid (resumeStep tid))).run initCtx =
    .ok (v, last) at body
  unfold growingStacks at body
  dsimp only [StateT.run] at body
  generalize fuelEq : initCtx.answers.length + 1 = fuel at body
  generalize stateEq : initCtx.kernel = state at body pk0 ready0 quiet0 disj0 floor0
  generalize answersEq : initCtx.answers = ans at body
  clear fuelEq stateEq answersEq pk ready quiet disj start low floor
  induction fuel generalizing state ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at body => lhs; whnf
    split at body
    · rename_i sp start count rem hstep
      dsimp only at body
      split at body
      · rename_i stack hmap
        have target : ValidGrowthTarget state sp start count :=
          GrewStep pk0 ready0 quiet0 disj0 hstep
        have hgrow : AvoidRel Q state
            (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer Q state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' => GrewStep pk' ready0 quiet0 disj0 hstep)
        have htasks :
            (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind).tasks =
              state.tasks :=
          (Quiet.grow state ⟨sp⟩ start count stack.permissions stack.kind).tasks
        have hsideG := SideKept.grow state ⟨sp⟩ start count stack.permissions stack.kind
        exact ih _ (hgrow.prefixData pk0) (hsideG.ready ready0)
          (fun task h1 ht => quiet0 task h1 (by simpa only [KernelData.task?, htasks] using ht))
          (fun task e w ht => disj0 task e w (by simpa only [KernelData.task?, htasks] using ht))
          (floor0_grow floor0 target hmap) _ body
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain ⟨avoid, lay, _⟩ := LowWalk.withDriverRelease_ok pk0 ready0 quiet0 disj0 accepted
      exact low_of_floor0 pk0 (avoid.prefixData pk0) lay floor0
    · contradiction

end

end LowResume

/-- The resume walk's source facts at an invariant state; discharged below `Machine/Invariant.lean`
from `Invariant.extra` (`Cut.resumeSource`, Cut/Arrival.lean). -/
def ResumeSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s →
    PrefixData s.external ∧ ∃ Q : Nat → Prop, ∀ task entry wait, s.external.task? pid1 = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q pid1 wait

/-- An accepted resume keeps `LowAbsent`: the retry wrapper's growths are valid targets, so PID 1's
start above `lowTop`, and the accepted retry body with the driver sweep keeps the presence of
every page entry of PID 1's space (`LowResume.of_source`). -/
theorem LowStep.resume (src : ResumeSource) {h s w u es tid answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : LowStep s.external u.external := by
  obtain ⟨pk, Q, writes⟩ := src inv mi
  refine LowResume.of_source (Q := Q) pk mi
    (imageFloor_of_layout inv.endpoint.refined.machine.images) ?_ step
  intro task entry wait found phase
  by_cases same : tid = pid1
  · subst same
    exact writes task entry wait found phase
  · exact .inl same

end ProvableZdr.Gate.Proof.Cut
