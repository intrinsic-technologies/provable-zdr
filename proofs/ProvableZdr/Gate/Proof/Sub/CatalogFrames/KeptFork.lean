import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate

/-! # fork (row 57) keeps the `.kept` frame

`fork` installs a new process and a duplicate of the caller's address space
(`AddressSpace.duplicate`), with a backing store that only allocates fresh pages. The seal
survives (`sealed_fork`):

- the duplicate has the caller's regions, unlocked (`dup_regions`): the same starts, lengths and
  kinds, so they stay disjoint and none maps a file shared;
- each of its pages with a backing is the caller's page, or a fresh copy at or above the old
  cursor (`dupInv`), which no file page is.

The caller's space is the current space of the kernel that `fork` reads right after it
(`from_spaceGet`, a walk lemma that keeps that fact), and the update is built from that kernel. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-! ## The duplicate fold -/

/-- Copy (`Files.duplicate_regions`): `fork` keeps every region, unlocked. -/
theorem dup_regions (sp : AddressSpace) (old : BackingStore) :
    (sp.duplicate old).1.regions = sp.regions.map (fun _ r => {r with locked := false}) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun acc : AddressSpace × BackingStore =>
    acc.1.regions = sp.regions.map (fun _ r => {r with locked := false})) _ _ rfl
  rintro ⟨ch,st⟩ ih ⟨page,d⟩ _
  dsimp only [Id.run, pure]
  repeat' first | exact ih | split

/-- Copy (`ForkCopy.dupEntry_allocation`): a step keeps the accumulator or copies one page to the
cursor and advances it. -/
theorem dupEntry_cases (sp : AddressSpace) (acc : AddressSpace × BackingStore)
    (x : Nat × AddressSpace.Page) :
    ForkCopy.dupEntry sp acc x = acc ∨
      ((ForkCopy.dupEntry sp acc x).1.pages =
          acc.1.pages.insert x.1 {x.2 with backing := some acc.2.nextPage} ∧
        (ForkCopy.dupEntry sp acc x).2.nextPage = acc.2.nextPage + 1) := by
  rcases acc with ⟨ch, st⟩
  rcases x with ⟨q, d⟩
  simp only [ForkCopy.dupEntry, Id.run, pure]
  repeat' first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩ | split

/-- What the duplicate of `sp` keeps from the backing store `old`: the cursor grows, the bytes
below the old cursor stay, and every page with a backing is `sp`'s or a fresh one. -/
structure DupInv (sp : AddressSpace) (old : BackingStore) (acc : AddressSpace × BackingStore) :
    Prop where
  next : old.nextPage ≤ acc.2.nextPage
  read : ∀ pb off, pb < old.nextPage → off < BackingStore.pageSize →
    acc.2.read pb off = old.read pb off
  pages : ∀ q d bp, acc.1.pages.get? q = some d → d.backing = some bp →
    sp.pages.get? q = some d ∨ (old.nextPage ≤ bp ∧ bp < acc.2.nextPage)

theorem dupInv (sp : AddressSpace) (old : BackingStore) : DupInv sp old (sp.duplicate old) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn (motive := DupInv sp old) _ _
    ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ found _ => .inl found⟩ ?_
  rintro acc inv ⟨q, d⟩ _
  change DupInv sp old (ForkCopy.dupEntry sp acc (q, d))
  obtain ⟨grow, keep, _⟩ := ForkCopy.dupEntry_spec sp acc (q, d)
  refine ⟨Nat.le_trans inv.next grow, fun pb off lo hoff =>
    (keep pb off (Nat.lt_of_lt_of_le lo inv.next) hoff).trans (inv.read pb off lo hoff), ?_⟩
  rcases dupEntry_cases sp acc (q, d) with same | ⟨pages, cursor⟩
  · rw [same]; exact inv.pages
  · intro i e bp found back
    rw [Std.TreeMap.get?_eq_getElem?, pages, Std.TreeMap.getElem?_insert] at found
    split at found
    · obtain rfl := Option.some.inj found
      obtain rfl : acc.2.nextPage = bp := Option.some.inj back
      exact .inr ⟨inv.next, by rw [cursor]; exact Nat.lt_succ_self _⟩
    · rcases inv.pages i e bp found back with src | ⟨lo, hi⟩
      · exact .inl src
      · exact .inr ⟨lo, Nat.lt_of_lt_of_le hi grow⟩

/-! ## The seal across fork's update -/

/-- The kernel `fork` installs: the new process, the duplicate of the current space, and the
duplicate's backing store. -/
theorem sealed_fork {k : KernelData} {sp : AddressSpace} (present : k.currentSpace? = some sp)
    (groupId : ProcessId) (group : Process) (spaceId : AddressSpaceId)
    (obs) :
    SealedFrame k { k with
      backing := (sp.duplicate k.backing).2
      processes := k.processes.insert groupId group
      spaces := k.spaces.insert spaceId (sp.duplicate k.backing).1
      time.observations := obs } := by
  intro sealed
  unfold KernelData.currentSpace? at present
  obtain ⟨t, _, found⟩ := Option.bind_eq_some_iff.mp present
  have inv := dupInv sp k.backing
  have lookup : ∀ id s, (k.spaces.insert spaceId (sp.duplicate k.backing).1).get? id = some s →
      s = (sp.duplicate k.backing).1 ∨ k.space? id = some s := by
    intro id s h
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h
    split at h
    · exact .inl (Option.some.inj h).symm
    · exact .inr h
  have mem : ∀ a b, (a, b) ∈ (sp.duplicate k.backing).1.regions.toList →
      ∃ r, (a, r) ∈ sp.regions.toList ∧ b = {r with locked := false} := by
    intro a b he
    rw [dup_regions, Std.TreeMap.toList_map, List.mem_map] at he
    obtain ⟨⟨a', r⟩, hr, heq⟩ := he
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨r, hr, rfl⟩
  refine ⟨⟨rfl, fun p hp off hoff => inv.read p off (sealed.allocated p hp) hoff⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    exact Nat.lt_of_lt_of_le (sealed.allocated p hp) inv.next
  · intro id s hs page data bp hpage hback hfile start region hreg lo hi
    rcases lookup id s hs with rfl | old
    · obtain ⟨r, hr, rfl⟩ := mem start region hreg
      rcases inv.pages page data bp hpage hback with src | ⟨lo', _⟩
      · exact sealed.covered _ sp found page data bp src hback hfile start r hr lo hi
      · exact absurd (sealed.allocated bp hfile) (Nat.not_lt_of_le lo')
    · exact sealed.covered id s old page data bp hpage hback hfile start region hreg lo hi
  · intro id s hs q d bp hq hb
    rcases lookup id s hs with rfl | old
    · rcases inv.pages q d bp hq hb with src | ⟨_, hi⟩
      · exact Nat.lt_of_lt_of_le (sealed.stored _ sp found q d bp src hb) inv.next
      · exact hi
    · exact Nat.lt_of_lt_of_le (sealed.stored id s old q d bp hq hb) inv.next
  · intro id s hs
    rcases lookup id s hs with rfl | old
    · obtain ⟨pos, pw⟩ := sealed.disjoint _ sp found
      rw [dup_regions, Std.TreeMap.toList_map]
      refine ⟨fun e he => ?_, List.pairwise_map.mpr pw⟩
      obtain ⟨e0, h0, rfl⟩ := List.mem_map.mp he
      exact pos e0 h0
    · exact sealed.disjoint id s old
  · rintro id s hs ⟨a, b⟩ he page w
    rcases lookup id s hs with rfl | old
    · obtain ⟨r, hr, rfl⟩ := mem a b he
      exact sealed.unshared _ sp found (a, r) hr page w
    · exact sealed.unshared id s old (a, b) he page w

theorem Kept.forkSpace {row : Footprint} {k : KernelData} {sp : AddressSpace}
    (present : k.currentSpace? = some sp) (groupId : ProcessId) (group : Process)
    (spaceId : AddressSpaceId) (obs) :
    Kept row k { k with
      backing := (sp.duplicate k.backing).2
      processes := k.processes.insert groupId group
      spaces := k.spaces.insert spaceId (sp.duplicate k.backing).1
      time.observations := obs } :=
  ⟨.of_ttys rfl, fun _ => rfl, fun _ => sealed_fork present groupId group spaceId obs,
    fun _ => rfl, fun _ => rfl, fun free => ⟨free.files, free.vms⟩, (dupInv sp k.backing).next⟩

/-! ## The walk -/

theorem getAddressSpace_run {ctx last : Context} {sp : AddressSpace}
    (ran : getAddressSpace.run ctx = .ok (sp, last)) :
    last.kernel = ctx.kernel ∧ ctx.kernel.currentSpace? = some sp := by
  unfold getAddressSpace at ran
  obtain ⟨c1, c2, hget, ran⟩ := run_bind_ok ran
  cases hget
  cases hcs : ctx.kernel.currentSpace? with
  | none => simp only [hcs] at ran; cases ran
  | some v => simp only [hcs] at ran; cases ran; exact ⟨rfl, rfl⟩

/-- Reading the current space and then the context: the space is the context kernel's current
space. -/
theorem from_spaceGet {R : KernelData → KernelData → Prop} {k : KernelData} {β : Type}
    {g : AddressSpace → Context → SysM β}
    (h : ∀ sp c, R k c.kernel → c.kernel.currentSpace? = some sp → From R k (g sp c)) :
    From R k (getAddressSpace >>= fun sp => get >>= fun c => g sp c) := by
  intro ctx last v prior ran
  obtain ⟨sp, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨c, mid2, r3, r4⟩ := run_bind_ok r2
  obtain ⟨same, cur⟩ := getAddressSpace_run r1
  cases r3
  rw [← same] at prior cur
  exact h sp _ prior cur prior r4

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine from_spaceGet (fun _ _ _ _ => ?_))

macro_rules
  | `(tactic| hwalk_leaf) =>
    `(tactic| ((with_reducible show Kept _ _ _); exact Kept.forkSpace (by assumption) _ _ _ _))

set_option maxHeartbeats 8000000 in
theorem kept_fork : Walk.Act (Kept .kept) Fork.execute := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD, 0, 0, 0, 0⟩
  change Walk.Act (Kept .kept) (Clone.execute args)
  have fork : args.isFork = true := by decide
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide
  have has (f : BitVec 32) (h : (BitVec.ofNat 32 Signal.SIGCHLD &&& f) = 0) :
      args.has f = false := by simp [args, Clone.Arguments.has, h]
  have stack : (args.stack != 0) = false := by decide
  simp only [Clone.execute, fork, flags, has Clone.CLONE_THREAD (by decide),
    has Clone.CLONE_SIGHAND (by decide), has Clone.CLONE_PARENT (by decide),
    has Clone.CLONE_SETTLS (by decide), has Clone.CLONE_PARENT_SETTID (by decide),
    has Clone.CLONE_FILES (by decide), has Clone.CLONE_FS (by decide),
    has Clone.CLONE_CHILD_SETTID (by decide), has Clone.CLONE_CHILD_CLEARTID (by decide),
    has Clone.CLONE_VM (by decide), has Clone.CLONE_NEWUSER (by decide),
    has Clone.CLONE_NEWPID (by decide), stack,
    Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  with_reducible refine Walk.Act.of_from (R := Kept .kept) (fun _ => ?_)
  repeat' hwalk

theorem frame_57 : HandlerFrame 57 (Handler.returning fun _ => Fork.execute) :=
  handlerFrame_of_kept fun _ => act_returning kept_fork

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
