import ProvableZdr.Gate.Proof.CrossTask

/-! Allocation bound and one-step memory frame for the peer-pages machine field.

`PageFrame k u` says where the page-table entries of `u` come from: the same address space of
`k`, a file page of `k`, or the allocation cursor. `PageAlloc` bounds the entries of PID 1, of
every other task and of the file cache by the cursor, and is what makes a newly allocated page
absent from every other space. `PageStep` composes the two along a kernel transition. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The parent mappings protected by the peer-pages field: writable and private anonymous. -/
def PeerSel (_ : Nat) (m : AddressSpace.Mapping) : Prop :=
  m.kind = .privateAnonymous ∧ m.permissions.write = true

/-- No task other than PID 1 has a page-table entry for `pb`. -/
def PeersOmit (k : KernelData) (pb : Nat) : Prop :=
  ∀ tid t, tid ≠ pid1 → k.task? tid = some t → SpaceOmits k t.space pb

/-- Every page-table entry of PID 1's space and of each other task's space, and every file
page, lies below the allocation cursor. -/
structure PageAlloc (k : KernelData) : Prop where
  parent : ∀ sp, k.space? ⟨0⟩ = some sp → ∀ q p : Nat,
    (sp.pages[q]?).bind (·.backing) = some p → p < k.backing.nextPage
  peers : PeerPagesBelow k k.backing.nextPage
  files : ∀ p ∈ k.fileSystem.pages, p < k.backing.nextPage
  apart : ∀ a pb, ParentPageAt PeerSel k a pb → pb ∉ k.fileSystem.pages

/-- Origins of the page-table entries after a kernel transition. -/
structure PageFrame (k u : KernelData) : Prop where
  cursor : k.backing.nextPage ≤ u.backing.nextPage
  tasks : TaskSpaceOrigins k u
  files : ∀ p ∈ u.fileSystem.pages,
    p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < u.backing.nextPage)
  raw : ∀ id (sp' : AddressSpace), u.space? id = some sp' → ∀ q p : Nat,
    (sp'.pages[q]?).bind (·.backing) = some p →
    (∃ (sp : AddressSpace) (q' : Nat), k.space? id = some sp ∧
      (sp.pages[q']?).bind (·.backing) = some p) ∨
    p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < u.backing.nextPage)
  sel : ∀ addr pb, ParentPageAt PeerSel u addr pb →
    (∃ a, ParentPageAt PeerSel k a pb) ∨
    (k.backing.nextPage ≤ pb ∧ pb ∉ u.fileSystem.pages ∧ PeersOmit u pb)

/-- A selected parent mapping is a page-table entry of space 0. -/
theorem ParentPageAt.raw {select k addr pb} (page : ParentPageAt select k addr pb) :
    ∃ sp, k.space? ⟨0⟩ = some sp ∧
      (sp.pages[addr / BackingStore.pageSize]?).bind (·.backing) = some pb := by
  obtain ⟨sp, m, vm, lookup, back, _⟩ := page
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at lookup
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at lookup
  obtain ⟨d, data, ⟨start, r, _, rfl⟩⟩ := lookup
  refine ⟨sp, vm, ?_⟩
  rw [Std.TreeMap.get?_eq_getElem?] at data
  rw [data]
  exact back

theorem PageAlloc.step {k u : KernelData} (a : PageAlloc k) (f : PageFrame k u) : PageAlloc u := by
  have old {id} {sp' : AddressSpace} {q p : Nat} (found : u.space? id = some sp')
      (page : (sp'.pages[q]?).bind (·.backing) = some p)
      (prior : ∀ (sp : AddressSpace) (q' : Nat), k.space? id = some sp →
        (sp.pages[q']?).bind (·.backing) = some p →
        p < k.backing.nextPage) : p < u.backing.nextPage := by
    rcases f.raw id sp' found q p page with ⟨sp, q', was, hit⟩ | file | ⟨_, fresh⟩
    · exact Nat.lt_of_lt_of_le (prior sp q' was hit) f.cursor
    · exact Nat.lt_of_lt_of_le (a.files p file) f.cursor
    · exact fresh
  refine ⟨fun sp found q p page => old found page (fun sp q' was hit => a.parent sp was q' p hit),
    ?_, ?_, ?_⟩
  · intro tid t other found
    obtain ⟨prev, was, same⟩ := f.tasks tid t found
    obtain ⟨nz, bound⟩ := a.peers tid prev other was
    refine ⟨same ▸ nz, fun sp seen q p page => old seen page (fun sp0 q' was' hit => ?_)⟩
    exact bound sp0 (by rw [same]; exact was') q' p hit
  · intro p mem
    rcases f.files p mem with was | ⟨_, fresh⟩
    · exact Nat.lt_of_lt_of_le (a.files p was) f.cursor
    · exact fresh
  · intro addr pb page mem
    rcases f.sel addr pb page with ⟨a', prior⟩ | ⟨_, out, _⟩
    · obtain ⟨sp, vm, hit⟩ := prior.raw
      rcases f.files pb mem with was | ⟨fresh, _⟩
      · exact a.apart a' pb prior was
      · exact Nat.not_le_of_lt (a.parent sp vm _ pb hit) fresh
    · exact out mem

theorem PageFrame.refl (k : KernelData) : PageFrame k k :=
  ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem,
    fun _ sp found q _ page => .inl ⟨sp, q, found, page⟩, fun addr _ page => .inl ⟨addr, page⟩⟩

theorem PageFrame.trans {a b c : KernelData} (mid : PageAlloc b) (ab : PageFrame a b)
    (bc : PageFrame b c) : PageFrame a c := by
  have fileOrigin {p} (mem : p ∈ b.fileSystem.pages) :
      p ∈ a.fileSystem.pages ∨ (a.backing.nextPage ≤ p ∧ p < c.backing.nextPage) := by
    rcases ab.files p mem with was | ⟨lo, hi⟩
    · exact .inl was
    · exact .inr ⟨lo, Nat.lt_of_lt_of_le hi bc.cursor⟩
  refine ⟨Nat.le_trans ab.cursor bc.cursor, ?_, ?_, ?_, ?_⟩
  · intro tid t found
    obtain ⟨m, was, same⟩ := bc.tasks tid t found
    obtain ⟨o, first, eq⟩ := ab.tasks tid m was
    exact ⟨o, first, eq.trans same⟩
  · intro p mem
    rcases bc.files p mem with was | ⟨lo, hi⟩
    · exact fileOrigin was
    · exact .inr ⟨Nat.le_trans ab.cursor lo, hi⟩
  · intro id sp' found q p page
    rcases bc.raw id sp' found q p page with ⟨sp, q', was, hit⟩ | file | ⟨lo, hi⟩
    · rcases ab.raw id sp was q' p hit with ⟨sp0, q0, was0, hit0⟩ | file | ⟨lo, hi⟩
      · exact .inl ⟨sp0, q0, was0, hit0⟩
      · exact .inr (.inl file)
      · exact .inr (.inr ⟨lo, Nat.lt_of_lt_of_le hi bc.cursor⟩)
    · rcases fileOrigin file with was | fresh
      · exact .inr (.inl was)
      · exact .inr (.inr fresh)
    · exact .inr (.inr ⟨Nat.le_trans ab.cursor lo, hi⟩)
  · intro addr pb page
    rcases bc.sel addr pb page with ⟨a', prior⟩ | ⟨lo, out, absent⟩
    · rcases ab.sel a' pb prior with first | ⟨lo, out, absent⟩
      · exact .inl first
      · obtain ⟨sp, vm, hit⟩ := prior.raw
        have low : pb < b.backing.nextPage := mid.parent sp vm _ pb hit
        refine .inr ⟨lo, ?_, ?_⟩
        · intro mem
          rcases bc.files pb mem with was | ⟨fresh, _⟩
          · exact out was
          · exact Nat.not_le_of_lt low fresh
        · intro tid t other found sp' seen q same
          obtain ⟨m, was, eq⟩ := bc.tasks tid t found
          rcases bc.raw t.space sp' seen q pb same with ⟨sp0, q0, was0, hit0⟩ | file | ⟨fresh, _⟩
          · exact absent tid m other was sp0 (by rw [eq]; exact was0) q0 hit0
          · exact out file
          · exact Nat.not_le_of_lt low fresh
    · exact .inr ⟨Nat.le_trans ab.cursor lo, out, absent⟩

/-- A transition that keeps the address-space table and the filesystem. -/
theorem PageFrame.of_tables {k u : KernelData} (spaces : u.spaces = k.spaces)
    (files : u.fileSystem = k.fileSystem) (tasks : TaskSpaceOrigins k u)
    (cursor : k.backing.nextPage ≤ u.backing.nextPage) : PageFrame k u := by
  refine ⟨cursor, tasks, fun p mem => .inl (files ▸ mem), ?_, ?_⟩
  · intro id sp' found q p page
    exact .inl ⟨sp', q, by simpa only [KernelData.space?, spaces] using found, page⟩
  · rintro addr pb ⟨sp, m, vm, rest⟩
    exact .inl ⟨addr, sp, m, by simpa only [KernelData.space?, spaces] using vm, rest⟩

/-- A kernel transition whose page origins hold whenever its source is allocated. -/
def PageStep (k u : KernelData) : Prop := PageAlloc k → PageFrame k u

theorem PageStep.refl (k : KernelData) : PageStep k k := fun _ => .refl k

theorem PageStep.of_frame {k u : KernelData} (f : PageFrame k u) : PageStep k u := fun _ => f

theorem PageStep.trans {a b c : KernelData} (ab : PageStep a b) (bc : PageStep b c) :
    PageStep a c := fun alloc =>
  (ab alloc).trans (alloc.step (ab alloc)) (bc (alloc.step (ab alloc)))

/-- The peer-pages conclusion for a selected parent mapping of the successor. -/
theorem peerPagesOmit_of_frame {k u : KernelData}
    (old : ∀ a pb, ParentPageAt PeerSel k a pb → PeerPagesOmit k pb)
    (alloc : PageAlloc k) (frame : PageFrame k u) {addr pb}
    (page : ParentPageAt PeerSel u addr pb) :
    PeerPagesOmit u pb ∧ pb < u.backing.nextPage := by
  have next := alloc.step frame
  obtain ⟨sp, vm, hit⟩ := page.raw
  refine ⟨⟨fun tid t other found => ?_⟩, next.parent sp vm _ pb hit⟩
  obtain ⟨prev, was, same⟩ := frame.tasks tid t found
  have nz : t.space ≠ ⟨0⟩ := same ▸ (alloc.peers tid prev other was).1
  refine ⟨nz, ?_⟩
  rcases frame.sel addr pb page with ⟨a, prior⟩ | ⟨_, _, absent⟩
  · have peers := old a pb prior
    have out := alloc.apart a pb prior
    obtain ⟨sp0, vm0, hit0⟩ := prior.raw
    have low := alloc.parent sp0 vm0 _ pb hit0
    intro sp' seen q same'
    rcases frame.raw t.space sp' seen q pb same' with ⟨sp1, q1, was1, hit1⟩ | file | ⟨fresh, _⟩
    · exact (peers.peer tid prev other was).2 sp1 (by rw [same]; exact was1) q1 hit1
    · exact out file
    · exact Nat.not_le_of_lt low fresh
  · exact absent tid t other found

end ProvableZdr.Gate.Proof
