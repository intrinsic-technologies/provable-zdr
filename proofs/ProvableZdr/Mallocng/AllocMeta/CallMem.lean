import ProvableZdr.Mallocng.AllocMeta.Paths
import ProvableZdr.Llama2c.Musl.Mman.Mmap
import ProvableZdr.Llama2c.Basic.Space.Success

/-!
# Memory through a heap call's kernel calls

`alloc_meta`'s new-area paths call `__mprotect` and `__mmap` and make three raw `brk` calls. Each
call changes the caller's memory in three ways: the address space changes on some pages (the
call's effect), the wrapper's own stores change some bytes, and the kernel fields change by a
phase of the calling task and timer expiries. `CallMem z z' Chg W` sums this up: mappings change
only on the bytes `Chg`, a byte outside `Chg` changes only inside the ranges `W`, the file system
and its backing pages are kept, and `KernelKept`. Calls compose (`CallMem.trans`), and a heap frame
followed by a call whose changes lie in heap regions or in the frame's ranges is a heap frame
(`HeapFrameW.then_call`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-! ## The kernel fields -/

namespace KernelKept

variable {a b c : KernelData}

/-- Expiries change only the open files and the clock. -/
theorem expired_eq {x y : KernelData} (h : TimersExpired x y) :
    { y with openFiles := x.openFiles, time := x.time } = x := timers_rest h

/-- A tree update of one address-space ID preserves every other lookup. -/
theorem space?_modify_ne (k : KernelData) (id sid : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (different : sid ≠ id) : (k.modifySpace id f).space? sid = k.space? sid := by
  have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
  letI : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_swap := by intro a b; rw [cmp, cmp]; exact Std.OrientedCmp.eq_swap
    isLE_trans := by intro a b c; rw [cmp, cmp, cmp]; exact Std.TransCmp.isLE_trans }
  have ne : compare id sid ≠ .eq := by
    rw [cmp]; intro equal
    exact different (by cases id; cases sid; congr; exact (Nat.compare_eq_eq.mp equal).symm)
  change (k.spaces.modify id f)[sid]? = k.spaces[sid]?
  rw [Std.TreeMap.getElem?_modify, ite_eq_right ne]

/-- Compose a concrete memory change with a kernel frame, retaining every other
space and the origin of file mappings in the selected one. -/
theorem of_memoryChange (h : KernelKept a b) {t : Task} (cur : b.currentTask? = some t)
    (fields : { c with spaces := b.spaces, backing := b.backing } = b)
    (other : ∀ sid, sid ≠ t.space → c.space? sid = b.space? sid)
    (files : MappingOrigins b c) : KernelKept a c := by
  have original := h
  obtain ⟨tid, task, ph, k, sel, found, times, eq, kept, oldFiles⟩ := h
  have entry : a.currentTask? = some task := by simp [KernelData.currentTask?, sel, found]
  have same := original.currentSpaceId entry cur
  refine ⟨tid, task, ph, k, sel, found, times, ?_, fun sid ne =>
    (other sid (same ▸ ne)).trans (kept sid ne), oldFiles.trans files⟩
  change { { c with spaces := b.spaces, backing := b.backing } with spaces := k.spaces, backing := k.backing } = k
  rw [fields, eq]

/-- An operation on just the selected address space, including a break or permission change. -/
theorem modifySpace (h : KernelKept a b) {t : Task} (cur : b.currentTask? = some t)
    (f : AddressSpace → AddressSpace) (files : MappingOrigins b (b.modifySpace t.space f)) :
    KernelKept a (b.modifySpace t.space f) :=
  h.of_memoryChange cur (by cases b; rfl) (fun sid ne => space?_modify_ne _ _ sid _ ne) files

/-- Fresh mappings contribute only private anonymous pages. Every output file
mapping comes from outside the updated page interval, where the frame is exact. -/
theorem mapFreshPages (h : KernelKept a b) {t : Task} (cur : b.currentTask? = some t)
    {sp : AddressSpace} (found : b.space? t.space = some sp) (ok : ProvableZdr.Llama2c.Basic.Space.RegionsOk sp)
    (start count : Nat) (perm : AddressSpace.Permissions) :
    KernelKept a (b.mapFreshPages t.space start count perm) := by
  apply h.of_memoryChange cur (by cases b; rfl)
    (fun sid ne => space?_modify_ne (b.allocateZeroed count).2 t.space sid _ ne)
  intro x mp mapped tracked
  change (Memory.space (b.mapFreshPages t.space start count perm)).mappingAt? x = some mp at mapped
  by_cases outside : ProvableZdr.Llama2c.Basic.Space.Outside start count x
  · have same := (ProvableZdr.Llama2c.Basic.Space.fresh cur found ok start count perm).mappings x outside
    exact ⟨mp, same.symm.trans mapped, rfl⟩
  · rw [ProvableZdr.Llama2c.Basic.Space.fresh_mappingAt cur found ok start count perm outside] at mapped
    obtain rfl := Option.some.inj mapped
    exact (tracked rfl).elim

/-- Timer expiries after keep the fields. -/
theorem timers (h : KernelKept a b) {c : KernelData} (hist : TimersExpired b c) : KernelKept a c := by
  induction hist with
  | refl => exact h
  | expire tm found target armed _ ih => exact ih (h.expiredKernel tm found target armed)

/-- A change of the current task's phase after keeps the fields. -/
theorem setPhase (h : KernelKept a b) {t : Tid} {task : Task} (hc : b.current = some t)
    (found : b.task? t = some task) (q : Task.Phase) :
    KernelKept a (b.setTask t { task with phase := q }) := by
  have phaseFiles : MappingOrigins a (b.setTask t { task with phase := q }) :=
    h.mappingOrigins.trans (.of_mappings fun x => by
      simp only [Memory.space, currentSpace_setTask _ _ _ _ hc found (show ({ task with phase := q } : Task).space = task.space from rfl)])
  obtain ⟨t₁, task₁, p, k, cur, f₁, times, eq, other, _⟩ := h
  have mem := TimersExpired.memory times
  have bk : b = { k with spaces := b.spaces, backing := b.backing } := by rw [← eq]
  have tcur : t = t₁ := by
    have e1 : b.current = k.current := by rw [bk]
    rw [hc, mem.2.2.1] at e1
    exact Option.some.inj (e1.trans cur)
  subst tcur
  have tk : b.task? t = some { task₁ with phase := p } := by
    have e : b.tasks = (a.setTask t { task₁ with phase := p }).tasks := by rw [bk]; exact mem.2.2.2
    change b.tasks.get? t = _
    rw [e]
    change (a.setTask t _).task? t = _
    rw [task?_setTask, ite_eq_left rfl]
  rw [found] at tk
  cases tk
  refine ⟨t, task₁, q, k.setTask t { task₁ with phase := q }, cur, f₁, ?_, ?_, other, phaseFiles⟩
  · have lifted := times.mapKernel (fun z => z.setTask t { task₁ with phase := q }) (fun _ => rfl)
      (fun z file st dl tm => ⟨tm, (expiredKernel_setTask ..).symm⟩)
    rw [setTask_setTask_of_present f₁] at lifted
    exact lifted
  · rw [bk]; rfl

/-- **Composition.** -/
theorem trans (h₁ : KernelKept a b) (h₂ : KernelKept b c) : KernelKept a c := by
  obtain ⟨t, task, q, k₂, cb, fb, times₂, eq₂, other₂, files₂⟩ := h₂
  have mid : KernelKept a (b.setTask t { task with phase := q }) := h₁.setPhase cb fb q
  have hk := mid.timers times₂
  obtain ⟨t', task', p', k', ca, fa, times', eq', other'⟩ := hk
  refine ⟨t', task', p', k', ca, fa, times', by rw [← eq', ← eq₂], ?_, h₁.mappingOrigins.trans files₂⟩
  have before : a.currentTask? = some task' := by simp [KernelData.currentTask?, ca, fa]
  have middle : b.currentTask? = some task := by simp [KernelData.currentTask?, cb, fb]
  have same := h₁.currentSpaceId before middle
  intro sid ne
  exact (other₂ sid (same ▸ ne)).trans (h₁.otherSpaces before sid ne)

/-- A change of the current task's phase. -/
theorem of_phase {t : Tid} (h : PhaseChanged a b t) (cur : a.current = some t) : KernelKept a b := by
  obtain ⟨task, ph, found, -, -, rfl⟩ := h
  exact (refl cur found).setPhase cur found ph

end KernelKept

/-- The kernel facts the calls need do not read the address spaces or the backing store. -/
theorem callsReady_spaces {k : KernelData} (h : Musl.CallsReady k)
    (S : Std.TreeMap AddressSpaceId AddressSpace compare) (B : BackingStore) :
    Musl.CallsReady { k with spaces := S, backing := B } :=
  ⟨fun task ht => h.quiet task ht, ⟨h.kvm.files, h.kvm.vms⟩, fun t a hit => h.noHandler t a hit⟩

/-- A change of the current task's phase keeps the kernel facts the calls need. -/
theorem callsReady_setPhase {k : KernelData} (h : Musl.CallsReady k) {t : Tid} {task : Task}
    (found : k.task? t = some task) (q : Task.Phase) :
    Musl.CallsReady (k.setTask t { task with phase := q }) := by
  refine ⟨?_, ⟨h.kvm.files, h.kvm.vms⟩, ?_⟩
  · exact h.quiet.updateTask found rfl (·.withPhase q)
  · intro t' a hit
    refine h.noHandler t' a ((HandlerAt.congr (k := k.setTask t { task with phase := q }) (k₀ := k) ?_ rfl).mp hit)
    rw [task?_setTask]
    split
    · rename_i e; subst e; rw [found]; rfl
    · rfl

/-- **The kernel facts the calls need, through kept kernel fields.** -/
theorem Musl.CallsReady.of_kernelKept {m m' : KernelData} (r : Musl.CallsReady m)
    (h : KernelKept m m') : Musl.CallsReady m' := by
  obtain ⟨t, task, ph, k, -, found, times, eq, _⟩ := h
  have rk : Musl.CallsReady k := Musl.CallsReady.expiryKeeps.along times (callsReady_setPhase r found ph)
  have e : m' = { k with spaces := m'.spaces, backing := m'.backing } := by rw [← eq]
  rw [e]
  exact callsReady_spaces rk _ _

/-! ## The memory -/

/-- **A call's effect on the caller's memory**, from `z` to `z'`: mappings change only on the bytes
`Chg`; a user byte outside `Chg` changes only inside the ranges `W`; the file system and every
byte of its backing pages are kept; and the kernel fields (`KernelKept`). -/
structure CallMem (z z' : KernelData) (Chg : Nat → Prop) (W : List Range) : Prop where
  maps : ∀ x, ¬ Chg x → (Memory.space z').mappingAt? x = (Memory.space z).mappingAt? x
  bytes : ∀ x : BitVec 64, x.toNat < Memory.userLimit → ¬ Chg x.toNat → OutsideAll W x.toNat →
    memByte z' x = memByte z x
  files : z'.fileSystem = z.fileSystem ∧ ∀ p ∈ z.fileSystem.pages, ∀ off,
    off < BackingStore.pageSize → z'.backing.read p off = z.backing.read p off
  kernel : KernelKept z z'

namespace CallMem

variable {z z₁ z₂ : KernelData} {Chg Chg' : Nat → Prop} {W W' : List Range}

theorem trans (h : CallMem z z₁ Chg W) (h' : CallMem z₁ z₂ Chg' W') :
    CallMem z z₂ (fun x => Chg x ∨ Chg' x) (W ++ W') := by
  refine ⟨fun x hx => (h'.maps x (fun c => hx (.inr c))).trans (h.maps x (fun c => hx (.inl c))),
    fun x lx hx out => ?_, ⟨h'.files.1.trans h.files.1, fun p hp off ho => ?_⟩,
    h.kernel.trans h'.kernel⟩
  · have o1 : OutsideAll W x.toNat := fun w hw => out w (List.mem_append_left _ hw)
    have o2 : OutsideAll W' x.toNat := fun w hw => out w (List.mem_append_right _ hw)
    exact (h'.bytes x lx (fun c => hx (.inr c)) o2).trans (h.bytes x lx (fun c => hx (.inl c)) o1)
  · rw [h'.files.2 p (h.files.1 ▸ hp) off ho]; exact h.files.2 p hp off ho

theorem mono (h : CallMem z z₁ Chg W) {Chg' : Nat → Prop} (hc : ∀ x, Chg x → Chg' x)
    {W' : List Range} (hw : ∀ x, OutsideAll W' x → OutsideAll W x) : CallMem z z₁ Chg' W' :=
  ⟨fun x hx => h.maps x (fun c => hx (hc x c)), fun x lx hx out => h.bytes x lx (fun c => hx (hc _ c)) (hw _ out),
    h.files, h.kernel⟩

/-- No change, for kernel data with a current address space. -/
theorem refl (sp : ∃ sp, z.currentSpace? = some sp) (Chg : Nat → Prop) (W : List Range) :
    CallMem z z Chg W :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨rfl, fun _ _ _ _ => rfl⟩, KernelKept.refl_of_space sp⟩

/-- Stores into writable ranges. -/
theorem of_kept {code : CodeMap} (kb : KeptBytes z z₁ W) (inj : AllInjective z)
    (files : ProvableZdr.Llama2c.Basic.Space.FilesApart z) (sp : ∃ sp, z.currentSpace? = some sp)
    (wr : ∀ w ∈ W, Writable code z w.1 w.2) (Chg : Nat → Prop) : CallMem z z₁ Chg W := by
  refine ⟨fun x _ => by rw [kb.space], fun x lx _ out => kb.bytes x lx fun w hw => ?_, ?_, ?_⟩
  · have lw := (wr w hw).1
    refine inj.apart (by omega) lw ?_
    have := out w hw
    unfold NumDisjoint; dsimp only; omega
  · obtain ⟨b, rfl⟩ := kb.eq
    refine ⟨rfl, fun p hp off hoff => kb.cells p off hoff fun w hw j hj hl => ?_⟩
    exact writable_noFile files (wr w hw) hj hl hp
  · obtain ⟨b, rfl⟩ := kb.eq
    exact (KernelKept.refl_of_space sp).backing b

/-- Timer expiries. -/
theorem of_timers (h : TimersExpired z z₁) (sp : ∃ sp, z.currentSpace? = some sp) (Chg : Nat → Prop)
    (W : List Range) : CallMem z z₁ Chg W := by
  have e := KernelKept.expired_eq h
  have sp' : Memory.space z₁ = Memory.space z := by
    unfold Memory.space; rw [(TimersExpired.memory h).1]
  have bk : z₁.backing = z.backing := (TimersExpired.memory h).2.1
  have fs : z₁.fileSystem = z.fileSystem := by rw [← e]
  refine ⟨fun x _ => by rw [sp'], fun x lx _ _ => ?_, ⟨fs, fun p _ off _ => by rw [bk]⟩,
    (KernelKept.refl_of_space sp).timers h⟩
  rw [memByte_kernel _ _ lx, memByte_kernel _ _ lx]
  unfold Memory.byte; rw [sp', bk]

/-- A change of the current task's phase. -/
theorem of_phase {t : Tid} (h : PhaseChanged z z₁ t) (cur : z.current = some t) (Chg : Nat → Prop)
    (W : List Range) : CallMem z z₁ Chg W := by
  have mem := PhaseChanged.memory h cur
  have sp' : Memory.space z₁ = Memory.space z := by unfold Memory.space; rw [mem.1]
  have fs : z₁.fileSystem = z.fileSystem := by obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl
  refine ⟨fun x _ => by rw [sp'], fun x lx _ _ => ?_, ⟨fs, fun p _ off _ => by rw [mem.2]⟩,
    KernelKept.of_phase h cur⟩
  rw [memByte_kernel _ _ lx, memByte_kernel _ _ lx]
  unfold Memory.byte; rw [sp', mem.2]

/-- **An address-space effect**: `Basic.Space.Frame` outside `Chg`, every mapped byte's backing page
allocated, and only the address spaces and the backing store changed. -/
theorem of_frame (fr : ProvableZdr.Llama2c.Basic.Space.Frame z z₁ (fun x => ¬ Chg x))
    (alloc : ProvableZdr.Llama2c.Basic.Space.Allocated z) (hk : KernelKept z z₁) (W : List Range) :
    CallMem z z₁ Chg W := by
  refine ⟨fun x hx => fr.mappings x hx, fun x lx hx _ => ?_, ⟨fr.tree, fun p hp off ho =>
    fr.backing p (alloc.files p hp) off ho⟩, hk⟩
  rw [memByte_kernel _ _ lx, memByte_kernel _ _ lx]
  unfold Memory.byte
  rw [fr.location hx]
  cases loc : Memory.location (Memory.space z) x.toNat with
  | none => rfl
  | some cell =>
    exact fr.backing cell.1 (alloc.mapped _ _ _ loc) _
      (LinuxUserProofs.Memory.location_offset _ _ _ _ loc)

end CallMem

/-- A byte in a range. -/
def InRange (w : Range) (x : Nat) : Prop := w.1.toNat ≤ x ∧ x < w.1.toNat + w.2

/-- **A heap frame followed by a call** whose changes lie in heap regions (of the entry's heap or
the new one) or in the frame's ranges, the new heap's regions covering the old one's. -/
theorem HeapFrameW.then_call {H H₁ H₂ : HeapState} {W₀ W : List Range} {m z z' : KernelData}
    {Chg : Nat → Prop} (h : HeapFrameW H W₀ m z H₁) (cm : CallMem z z' Chg W)
    (hchg : ∀ x, Chg x → ∃ r ∈ H.regions ++ H₂.regions, InRange r.range x)
    (hW : ∀ w ∈ W, ∀ x, InRange w x → (∃ u ∈ W₀, InRange u x) ∨
      ∃ r ∈ H.regions ++ H₂.regions, InRange r.range x)
    (hcov : ∀ r ∈ H₁.regions, ∀ x, InRange r.range x → ∃ r' ∈ H.regions ++ H₂.regions, InRange r'.range x) :
    HeapFrameW H W₀ m z' H₂ := by
  have off1 : ∀ x, OffHeap H H₂ x → OffHeap H H₁ x := by
    intro x hx r hr hin
    rcases List.mem_append.1 hr with hr | hr
    · exact hx r (List.mem_append_left _ hr) hin
    · obtain ⟨r', hr', hin'⟩ := hcov r hr x hin
      exact hx r' hr' hin'
  have nchg : ∀ x, OffHeap H H₂ x → ¬ Chg x := fun x hx c => by
    obtain ⟨r, hr, hin⟩ := hchg x c
    exact hx r hr hin
  refine ⟨fun x hx => (cm.maps x (nchg x hx)).trans (h.mappings x (off1 x hx)),
    fun x lx hx out => ?_, ⟨cm.files.1.trans h.files.1, fun p hp off ho => ?_⟩,
    h.kernel.trans cm.kernel⟩
  · have outW : OutsideAll W x.toNat := by
      intro w hw hin
      rcases hW w hw x.toNat hin with ⟨u, hu, hin'⟩ | ⟨r, hr, hin'⟩
      · exact out u hu hin'
      · exact hx r hr hin'
    exact (cm.bytes x lx (nchg _ hx) outW).trans (h.bytes x lx (off1 _ hx) out)
  · rw [cm.files.2 p (h.files.1 ▸ hp) off ho]; exact h.files.2 p hp off ho

end ProvableZdr.Mallocng

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs X86Proofs.VM X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- **A block's instructions up to its last**: a thread whose block step does anything reaches,
in fewer instruction steps than its block has, a thread of the same function and frames whose next
step is the block step. -/
theorem steps_to_last {img : Image KernelData} {t : Thread KernelData} {F : Func KernelData}
    (hF : img.func t.fn = some F) (hs : t.blockStep img ≠ Thread.Outcome.stuck) :
    ∃ n u, StepsN img n t u ∧ n < max 1 ((F.counts t.label).length - t.index) ∧
      u.step img = t.blockStep img ∧ u.fn = t.fn ∧ u.stack = t.stack ∧ u.label = t.label := by
  generalize hm : (F.counts t.label).length - t.index = m
  induction m generalizing t with
  | zero =>
    have hlt : ¬ t.index + 1 < (F.counts t.label).length := by omega
    exact ⟨0, t, .zero t, by omega, by rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF],
      rfl, rfl, rfl⟩
  | succ m ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hstep := Thread.step_inside hF hlt
      cases hadv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | none =>
        rw [Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv] at hs
        exact absurd (by rfl) hs
      | some c =>
        rw [hadv] at hstep
        have hblock : ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep img =
            t.blockStep img := by
          rw [Thread.blockStep_of_func (t := { t with index := t.index + 1, cursor := c }) hF]
          change Thread.transfer img t.fn t.label t.stack (c.finish (dialect img.code)) = _
          rw [Cursor.finish_of_advance hadv, ← Thread.blockStep_of_func hF]
        obtain ⟨n, u, path, hn, hu, hfn, hst, hl⟩ :=
          ih (t := { t with index := t.index + 1, cursor := c }) hF (by rw [hblock]; exact hs)
            (by show (F.counts t.label).length - (t.index + 1) = m; omega)
        exact ⟨n + 1, u, .succ hstep path, by omega, hu.trans hblock, hfn, hst, hl⟩
    · exact ⟨0, t, .zero t, by omega, by rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF],
        rfl, rfl, rfl⟩

end ProvableZdr.Mallocng

namespace ProvableZdr.Mallocng.CallMem

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Range AllInjective KeptBytes)

variable {z z₁ : KernelData} {Chg : Nat → Prop} {W : List Range}

/-- A change of the current task's phase, given as the task's update. -/
theorem of_setPhase {t : Tid} {task : Task} (cur : z.current = some t) (found : z.task? t = some task)
    (q : Task.Phase) (Chg : Nat → Prop) (W : List Range) :
    CallMem z (z.setTask t { task with phase := q }) Chg W := by
  have hs : (z.setTask t { task with phase := q }).currentSpace? = z.currentSpace? :=
    currentSpace_setTask z t task _ cur found rfl
  have sp' : Memory.space (z.setTask t { task with phase := q }) = Memory.space z := by
    unfold Memory.space; rw [hs]
  refine ⟨fun x _ => by rw [sp'], fun x lx _ _ => ?_, ⟨rfl, fun _ _ _ _ => rfl⟩,
    (KernelKept.refl cur found).setPhase cur found q⟩
  rw [memByte_kernel _ _ lx, memByte_kernel _ _ lx]
  unfold Memory.byte; rw [sp']; rfl

/-- A wrapper's stores (`StoredThen`): stores into writable ranges, then expiries. -/
theorem of_stored {code : CodeMap} (st : ProvableZdr.Llama2c.Musl.Mman.StoredThen z z₁ W) (inj : AllInjective z)
    (files : ProvableZdr.Llama2c.Basic.Space.FilesApart z) (sp : ∃ sp, z.currentSpace? = some sp)
    (wr : ∀ w ∈ W, Writable code z w.1 w.2) (Chg : Nat → Prop) : CallMem z z₁ Chg W := by
  obtain ⟨k, kb, times⟩ := st
  have sp' : ∃ s, k.currentSpace? = some s := by
    obtain ⟨b, rfl⟩ := kb.eq; exact sp
  exact ((of_kept kb inj files sp wr Chg).trans (of_timers times sp' Chg [])).mono
    (fun x h => h.elim id id) (fun x h w hw => h w (by simpa using hw))

end ProvableZdr.Mallocng.CallMem
