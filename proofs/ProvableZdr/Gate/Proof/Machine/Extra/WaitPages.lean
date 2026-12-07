import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Growth
import ProvableZdr.Gate.Proof.Machine.Extra.WaitGrowth

/-! A retry can split and merge virtual regions. The materialized page at the
top determines the writable/anonymous property of both new boundary regions.
Away from these two keys, each winning region keeps its original kind and permissions. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private abbrev region_entry := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth ProvableZdr.Gate.Proof.Fields.File7.region_entry)
private abbrev clipped := (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion)

private def good (r : AddressSpace.Region) := r.permissions.write = true → r.kind = .privateAnonymous

private def pagesGood (sp : AddressSpace) : Prop :=
  ∀ {p d f r}, sp.pages[p]? = some d → sp.region? p = some (f,r) → good r

private def safeWrites (k : KernelData) : Prop := ∀ sp, k.space? ⟨0⟩ = some sp → pagesGood sp

private theorem advance {kind : AddressSpace.BackingKind} (n : Nat) :
    kind.advance n = .privateAnonymous ↔ kind = .privateAnonymous := by
  cases kind <;> simp [AddressSpace.BackingKind.advance]

private structure RegionChange (sp dst : AddressSpace) (st n : Nat) : Prop where
  added : ∃ r, dst.regions[st]? = some r ∧ good r
  top : ∀ r, dst.regions[st+n]? = some r → good r
  middle : ∀ k r, dst.regions[k]? = some r → st < k → k < st+n → False
  kept : ∀ k, k < st ∨ st+n < k → dst.regions[k]? = (sp.regions[k]?).map (clipped st k)
  data : ∀ p, ¬ (st ≤ p ∧ p < st+n) → dst.pages[p]? = sp.pages[p]?

private theorem RegionChange.safe {sp dst st n} (frame : RegionChange sp dst st n)
    (old : pagesGood sp) : pagesGood dst := by
  intro p d f r page region
  obtain ⟨has,lo,hi,maximal⟩ := region_entry region
  obtain ⟨fresh, key, ok⟩ := frame.added
  by_cases start : f = st
  · subst f; cases Option.some.inj (has.symm.trans key); exact ok
  by_cases top : f = st+n
  · exact frame.top _ (top ▸ has)
  have apart : f < st ∨ st+n < f := by
    by_cases left : f < st
    · exact .inl left
    · exact .inr (Nat.lt_of_not_ge fun right => frame.middle _ _ has (by omega) (by omega))
  have below : f < st → p < st := by
    intro pre; apply Nat.lt_of_not_ge; intro inPage; have := maximal _ _ key inPage; omega
  have outside : ¬ (st ≤ p ∧ p < st+n) := by rcases apart with a | a <;> first | have := below a; omega | omega
  rw [frame.data _ outside] at page
  rw [frame.kept _ apart] at has
  obtain ⟨prior, atKey, rfl⟩ := Option.map_eq_some_iff.mp has
  have best (j q) (hit : sp.regions[j]? = some q) (le : j ≤ p) : j ≤ f := by
    by_cases low : j ≤ f
    · exact low
    have far : j < st ∨ st+n < j := by
      rcases apart with a | a
      · exact .inl (by have := below a; omega)
      · exact .inr (by omega)
    apply maximal j (clipped st j q) _ le
    rw [frame.kept j far, hit]; rfl
  have cover : p < f+prior.pageCount := by
    change p < f+(if f < st then {prior with pageCount := min prior.pageCount (st-f)} else prior).pageCount at hi
    split at hi <;> (try dsimp only at hi) <;> omega
  have before : sp.region? p = some (f,prior) := by
    simp [AddressSpace.region?, VM.getEntryLE?_of_max _ atKey lo best, cover]
  have ok := old page before
  change good (if f < st then {prior with pageCount := min prior.pageCount (st-f)} else prior)
  split <;> exact ok

private theorem mapped_change (sp : AddressSpace) (st n base : Nat) (nz : 0 < n)
    {f : Nat} {r : AddressSpace.Region} (owner : sp.region? (st+n) = some (f,r)) (old : good r) :
    RegionChange sp (sp.mapPages st base n r.permissions (r.kind.advance (st+n-f)) true) st n := by
  let kind := r.kind.advance (st+n-f)
  let added : AddressSpace.Region := {pageCount := n, permissions := r.permissions, kind, growsDown := true}
  have own : VM.Owns (sp.mapPages st base n r.permissions kind true) st added := VM.owns_mapRegion_new sp st added _ nz
  refine ⟨⟨added, own.1, fun w => (advance _).mpr (old w)⟩, ?_, ?_, ?_, ?_⟩
  · intro endRegion seen
    obtain ⟨hit,lo,hi,best⟩ := region_entry owner
    have last : ∀ j, f < j → j ≤ st+n → sp.regions[j]? = none := by
      intro j lower upper
      cases row : sp.regions[j]? with
      | none => rfl
      | some q => have := best _ _ row upper; omega
    have bound := (privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth ProvableZdr.Gate.Proof.PageStep.boundary)
      hit lo hi last nz base r.permissions kind
    cases Option.some.inj (seen.symm.trans bound)
    intro w; exact (advance _).mpr (old w)
  · intro j q seen lo hi
    obtain left | right := own.2.2 _ _ seen (Nat.ne_of_gt lo)
    · omega
    · change st+n ≤ j at right; omega
  · intro j apart
    exact (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.mapPages_kept_region)
      _ _ _ _ _ _ _ _ (Nat.ne_of_gt nz) apart
  · intro p outside
    unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ (Nat.ne_of_gt nz),ite_eq_right outside]

private theorem RegionChange.merge {sp dst st n} (frame : RegionChange sp dst st n) (nz : 0 < n)
    (r : AddressSpace.Region) (ok : good r) :
    RegionChange sp {dst with regions := (dst.regions.erase (st+n)).insert st r} st n := by
  refine ⟨⟨r,by simp,ok⟩, ?_, ?_, ?_, frame.data⟩
  · intro q seen
    simp only [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq, show st ≠ st+n by omega, ↓reduceIte] at seen
    contradiction
  · intro j q seen lo hi
    apply frame.middle j q _ lo hi
    simpa [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq,
      show st ≠ j by omega, show st+n ≠ j by omega] using seen
  · intro j apart
    simpa [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq,
      show st ≠ j by rcases apart with h|h <;> omega, show st+n ≠ j by rcases apart with h|h <;> omega]
      using frame.kept j apart

private theorem grow_safe {k id st n m} (old : safeWrites k)
    (upper : k.mappingAt? id ((st+n)*BackingStore.pageSize) = some m) :
    safeWrites (StackGrowth.grow k id st n m.permissions m.kind) := by
  intro dst got
  by_cases zero : n = 0
  · exact old dst (by simpa [StackGrowth.grow,zero] using got)
  change (StackGrowth.grow k id st n m.permissions m.kind).spaces[(⟨0⟩ : AddressSpaceId)]? = some dst at got
  simp only [StackGrowth.grow,beq_iff_eq,zero,↓reduceIte,KernelData.mapFreshPages,KernelData.modifySpace,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    rw [ite_eq_left eq] at got
    change ((k.spaces[_]?).map _).map _ = some dst at got
    obtain ⟨base, first, last⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨sp,found,rfl⟩ := Option.map_eq_some_iff.mp first
    have before : pagesGood sp := old sp found
    change k.space? ⟨0⟩ = some sp at found
    simp only [KernelData.mappingAt?, found, Option.bind_some, AddressSpace.mappingAt?,
      Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] at upper
    unfold AddressSpace.mapping? at upper
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at upper
    obtain ⟨d, data, ⟨f,r⟩, owner, rfl⟩ := upper
    have frame := mapped_change sp st n (k.allocateZeroed n).1 (Nat.pos_of_ne_zero zero) owner (before data owner)
    dsimp only at last
    split at last <;> try exact last ▸ frame.safe before
    rename_i added prev addedKey endKey
    split at last <;> try exact last ▸ frame.safe before
    subst dst
    apply (frame.merge _ _ _).safe before
    · omega
    · obtain ⟨q,hit,ok⟩ := frame.added
      cases Option.some.inj (hit.symm.trans addedKey)
      exact ok
  · exact old _ got

private theorem writes_of_pages {k : KernelData} (sp : AddressSpace) (found : k.space? ⟨0⟩ = some sp)
    (old : safeWrites k) {a m} (hit : sp.mappingAt? a = some m) (writable : m.permissions.write = true) :
    m.kind = .privateAnonymous := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
  obtain ⟨d, page, ⟨f,r⟩, region, rfl⟩ := hit
  exact (advance _).mpr (old sp found page region writable)

def AnonymousWrites (k : KernelData) : Prop :=
  ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
    m.permissions.write = true → m.kind = .privateAnonymous

private theorem pages_of_anonymous {k : KernelData} (anon : AnonymousWrites k) : safeWrites k := by
  intro sp found p d f r page owner writable
  have hit : sp.mappingAt? (p*BackingStore.pageSize) = some (r.mapping (p-f) d) := by
    simp [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize),
      AddressSpace.mapping?, page, owner]
  exact (advance _).mp (anon sp found _ _ hit writable)

theorem anonymous_of_growth {k u : KernelData} (old : AnonymousWrites k)
    (growth : KernelFrame.Grows k u) : AnonymousWrites u := by
  have safe : safeWrites u := growth.induct_state (A := safeWrites)
    (pages_of_anonymous old) (fun _ _ _ _ _ upper kept => grow_safe kept upper)
  exact fun sp row _ _ found write => writes_of_pages sp row safe found write

/-- Stack growth preserves the anonymous provenance of each writable PID-1 mapping. -/
theorem growth_anonymous {h s w k} (inv : Invariant installed h s w) (growth : KernelFrame.Grows s.external k)
    {sp a m} (space : k.space? ⟨0⟩ = some sp) (found : sp.mappingAt? a = some m)
    (write : m.permissions.write = true) : m.kind = .privateAnonymous := by
  exact anonymous_of_growth inv.endpoint.refined.machine.privateWrites.anonymous growth sp space a m found write

/-- Anonymous writable pages cannot produce a past-EOF stop for a parent store. -/
theorem write_no_past_end {k : KernelData}
    (anon : ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
      m.permissions.write = true → m.kind = .privateAnonymous) (address count : Nat) :
    k.pastEndStop? ⟨0⟩ .write address count = none := by
  cases sp : k.space? ⟨0⟩ with
  | none => simp [KernelData.pastEndStop?, sp]
  | some space =>
    simp only [KernelData.pastEndStop?, sp]
    generalize bound : space.accessiblePrefix k.backing .write address count = n
    by_cases less : n < count
    · cases seen : space.mappingAt? (address + n) with
      | none => simp [bound, less, seen, guard, bind, Option.bind, pure, Pure.pure]
      | some m =>
        have safePage : (m.permissions.allows .write && k.pastEndMayBeMapped m) = false := by
          cases perm : m.permissions.write with
          | false => simp [AddressSpace.Permissions.allows, perm]
          | true => simp [KernelData.pastEndMayBeMapped, anon space sp _ m seen perm, AddressSpace.BackingKind.filePage?]
        simp only [bind, Option.bind, bound, less, guard, pure, Pure.pure, ite_true, seen, safePage,
          Bool.false_eq_true, ite_false, failure, Alternative.failure]
    · simp [bound, less, guard, bind, Option.bind, pure, Pure.pure, failure, Alternative.failure]

/-- The same write bound holds after every retry growth. -/
theorem growth_no_past_end {h s w k} (inv : Invariant installed h s w) (growth : KernelFrame.Grows s.external k)
    (address count : Nat) : k.pastEndStop? ⟨0⟩ .write address count = none :=
  write_no_past_end (fun _ sp _ _ found => growth_anonymous inv growth sp found) address count

/-- The complete raw wait4 retry for a matching child with published status. -/
theorem zombie_retry_stop {h s w} (inv : Invariant installed h s w) {t entry child proc status addr answers why}
    (row : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.child (.pid child) addr 0))
    (off : s.external.current ≠ some pid1) (small : child.val < pidMaxLimit)
    (group : s.external.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (dead : proc.exitStatus = some status)
    (raw : LinuxUser.Syscalls.run s.external answers (LinuxUser.Syscalls.resume pid1) (Engine.cpuInfo P) = .error why) :
    Boot.QuietStop why :=
  zombie_retry_of_growth inv row blocked off small group parent dead
    (fun _ growth => growth_no_past_end inv growth _ _) raw

/-- The wait4 reduction from the saved entry. Missing, stale and unparented
children return ECHILD. A matched child without a live group has a published status. -/
theorem wait_stop_of_field {h s w task entry target addr usage answers stop}
    (inv : Invariant installed h s w) (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child target addr usage)) (off : s.external.current ≠ some pid1)
    (normal : answers.head? ≠ some LinuxUser.Syscalls.Answer.interrupt)
    (noLive : ¬ ∃ (child : Tid) (proc : LinuxUser.Process), target = .pid child ∧
      s.external.process? child.toProcessId = some proc ∧ proc.parentThread = some pid1 ∧ proc.exitStatus = none)
    (raw : LinuxUser.Syscalls.run s.external answers (LinuxUser.Syscalls.resume pid1) (Engine.cpuInfo P) = .error stop) :
    Boot.QuietStop stop := by
  have args := (field.blocked _ _ _ _ found blocked (.inl rfl)).1
  obtain ⟨_, _, _, _, rfl, _, child, _, small, _, rfl | rfl⟩ := args
  · obtain ⟨_, facts⟩ := mi.procs
    cases group : s.external.process? child.toProcessId with
    | none =>
      apply waitStopNoChildren found blocked off normal inv.endpoint.noKvm _ raw
      simp [show (({s.external with current := some pid1}).setTask pid1
        {task with phase := .syscall entry}).process? child.toProcessId = none from group]
    | some proc =>
      by_cases self : child.toProcessId = .namespaceInit
      · have absent := facts.initParent proc (self ▸ group)
        apply waitStopNoChildren found blocked off normal inv.endpoint.noKvm _ raw
        simp [show (({s.external with current := some pid1}).setTask pid1
          {task with phase := .syscall entry}).process? child.toProcessId = some proc from group,
          KernelData.parentProcess?, absent]
      · have parent := facts.parents _ _ group self
        cases status : proc.exitStatus with
        | none => exact (noLive ⟨child, proc, rfl, group, parent, status⟩).elim
        | some code => exact zombie_retry_stop inv found blocked off small group parent status raw
  · exact waitStopNoChildren found blocked off normal inv.endpoint.noKvm (by rfl) raw

end ProvableZdr.Gate.Proof.Extra.KernelStop
