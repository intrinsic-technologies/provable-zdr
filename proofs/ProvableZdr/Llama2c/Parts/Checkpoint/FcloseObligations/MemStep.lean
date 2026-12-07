import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.BuildTokenizer.ZeroFrame
import ProvableZdr.Mallocng.AllocMeta.Protect
import ProvableZdr.Mallocng.ScratchDepth.Interior.BrkFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.RawFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.SettledReply

/-! # Address-space monotonicity (`HeapMemStep`) and `HeapReply` safety

Provides:
1. `HeapMemStep k dest`: the 3-field address-space & backing-frontier relation
   (`nextPage` monotone, no new `growsDown = true` mappings, every newly mapped
   backing page is `≥ k.backing.nextPage`), proved for all four heap syscalls
   (`brk`, anonymous `mmap`, `mprotect`, `munmap`) as well as `SameMem` /
   backing-only / phase-change / timer-expiry steps.
2. `FreshAt400 p₀ k`: invariant that `p₀ < k.backing.nextPage` and any mapping
   at ELF header page `0x400` has backing `> p₀`, preserved by `HeapMemStep`.
3. `heapReplyCore`: discharges `MemoryPhase`, `Update`, `Space.FilesApart`,
   `Safe`, `PipeFrame`, `HeapMemStep`, `HeapSys`, and `KernelKept` directly from
   `HeapReply` + `PendingCall` + `Facts` (without needing `WalkState`).
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.MemStep

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Calls.AllocatorReplies ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Cleanup

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-! ## 1. `HeapMemStep` and `FreshAt400` -/

/-- Minimal address-space & backing-frontier monotonicity shared by every step
    inside `fopen` and `fclose` (instructions, timers, `open`, `close`, and all
    four allocator syscalls). -/
structure HeapMemStep (k dest : KernelData) : Prop where
  nextPage : k.backing.nextPage ≤ dest.backing.nextPage
  noNewGrow : ∀ page mp, (Memory.space dest).mapping? page = some mp → mp.growsDown = true →
    ∃ old, (Memory.space k).mapping? page = some old ∧ old.growsDown = true
  newFresh : ∀ page mp p, (Memory.space dest).mapping? page = some mp → mp.backing = some p →
    (∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = some p) ∨
    k.backing.nextPage ≤ p

theorem HeapMemStep.refl (k : KernelData) : HeapMemStep k k :=
  ⟨Nat.le_refl _, fun _ mp h g => ⟨mp, h, g⟩, fun _ mp _ h b => .inl ⟨mp, h, b⟩⟩

theorem HeapMemStep.trans {a b c : KernelData} (ab : HeapMemStep a b) (bc : HeapMemStep b c) :
    HeapMemStep a c := by
  refine ⟨Nat.le_trans ab.nextPage bc.nextPage, ?_, ?_⟩
  · intro page mp hm g
    obtain ⟨mid, hm', g'⟩ := bc.noNewGrow page mp hm g
    exact ab.noNewGrow page mid hm' g'
  · intro page mp p hm hb
    rcases bc.newFresh page mp p hm hb with ⟨mid, hm', hb'⟩ | fresh
    · exact ab.newFresh page mid p hm' hb'
    · exact .inr (Nat.le_trans ab.nextPage fresh)

theorem HeapMemStep.of_space_eq {k dest : KernelData}
    (sp : Memory.space dest = Memory.space k)
    (np : k.backing.nextPage ≤ dest.backing.nextPage) : HeapMemStep k dest :=
  ⟨np, fun _ mp h g => ⟨mp, sp ▸ h, g⟩, fun _ mp _ h b => .inl ⟨mp, sp ▸ h, b⟩⟩

theorem HeapMemStep.of_phase {k dest : KernelData} {tid : Tid}
    (cur : k.current = some tid) (ph : PhaseChanged k dest tid) : HeapMemStep k dest := by
  have mem := ph.memory cur
  have sp : Memory.space dest = Memory.space k := congrArg (·.getD {}) mem.1
  exact .of_space_eq sp (Nat.le_of_eq (congrArg BackingStore.nextPage mem.2).symm)

/-- Invariant used by contradiction to show page `0x400` cannot be unmapped at
    any interior heap reply: once `0x400` loses its original backing `p₀ < nextPage`,
    no subsequent step can ever restore `backing = some p₀`. -/
def FreshAt400 (p₀ : Nat) (k : KernelData) : Prop :=
  p₀ < k.backing.nextPage ∧
  ∀ mp p, (Memory.space k).mapping? 0x400 = some mp → mp.backing = some p → p₀ < p

theorem HeapMemStep.preserves_freshAt400 {k dest : KernelData} {p₀ : Nat}
    (step : HeapMemStep k dest) (h : FreshAt400 p₀ k) : FreshAt400 p₀ dest := by
  refine ⟨Nat.lt_of_lt_of_le h.1 step.nextPage, ?_⟩
  intro mp p hm hb
  rcases step.newFresh 0x400 mp p hm hb with ⟨old, hm', hb'⟩ | fresh
  · exact h.2 old p hm' hb'
  · exact Nat.lt_of_lt_of_le h.1 fresh

theorem HeapMemStep.preserves_nonStack {k dest : KernelData}
    (step : HeapMemStep k dest)
    (h : ∀ page ≤ 0x400, ∀ mp, (Memory.space k).mapping? page = some mp → mp.growsDown = false) :
    ∀ page ≤ 0x400, ∀ mp, (Memory.space dest).mapping? page = some mp → mp.growsDown = false := by
  intro page lo mp hm
  cases g : mp.growsDown with
  | false => rfl
  | true =>
    obtain ⟨old, hm', g'⟩ := step.noNewGrow page mp hm g
    have := h page lo old hm'
    rw [g'] at this
    exact absurd this (by decide)

/-! ## 2. `HeapMemStep` for the four atomic address-space edits -/

private theorem splitMemStep {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    HeapMemStep k (k.modifySpace task.space (·.splitRange first n)) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have fr := Basic.Space.splitRange cur found first n ok.2
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro page mp hm g
    have at_ : (Memory.space (k.modifySpace task.space (·.splitRange first n))).mappingAt? (page * 4096) = some mp := by
      simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hm
    have old := (fr.mappings (page * 4096) trivial).symm.trans at_
    exact ⟨mp, by simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using old, g⟩
  · intro page mp p hm hb
    have at_ : (Memory.space (k.modifySpace task.space (·.splitRange first n))).mappingAt? (page * 4096) = some mp := by
      simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hm
    have old := (fr.mappings (page * 4096) trivial).symm.trans at_
    exact .inl ⟨mp, by simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using old, hb⟩

private theorem unmapMemStep {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    HeapMemStep k (k.unmapPages task.space first n) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.unmapPages task.space first n) = sp.unmapPages first n :=
    (Basic.Space.space_modify cur found _).1
  have keep {page mp} (hm : (Memory.space (k.unmapPages task.space first n)).mapping? page = some mp) :
      (Memory.space k).mapping? page = some mp := by
    rw [dst, ← get?_mappings, unmapPages_mapping sp first n page ok.1 ok.2] at hm
    split at hm
    · exact src.symm ▸ (get?_mappings sp page).symm.trans hm
    · contradiction
  exact ⟨Nat.le_refl _, fun _ mp hm g => ⟨mp, keep hm, g⟩, fun _ mp _ hm b => .inl ⟨mp, keep hm, b⟩⟩

private theorem freshMemStep {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    HeapMemStep k (k.mapFreshPages task.space first n perm .privateAnonymous false) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.mapFreshPages task.space first n perm .privateAnonymous false) =
      sp.mapPages first k.backing.nextPage n perm .privateAnonymous false :=
    Basic.Space.fresh_space_eq cur found first n perm
  have np : k.backing.nextPage ≤ (k.mapFreshPages task.space first n perm .privateAnonymous false).backing.nextPage := by
    rw [Basic.Space.fresh_backing_eq]
    exact Nat.le_add_right k.backing.nextPage n
  refine ⟨np, ?_, ?_⟩
  · intro page mp hm g
    rw [dst, ← get?_mappings, mapPages_mapping sp first k.backing.nextPage n perm .privateAnonymous page ok.1 ok.2 false] at hm
    split at hm
    · cases Option.some.inj hm; cases g
    · exact ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, g⟩
  · intro page mp p hm hb
    rw [dst, ← get?_mappings, mapPages_mapping sp first k.backing.nextPage n perm .privateAnonymous page ok.1 ok.2 false] at hm
    split at hm
    · cases Option.some.inj hm
      cases hb
      exact .inr (Nat.le_add_right _ _)
    · exact .inl ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, hb⟩

private theorem protectMemStep {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    HeapMemStep k (k.modifySpace task.space (·.protectPages first n perm)) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.modifySpace task.space (·.protectPages first n perm)) =
      sp.protectPages first n perm := (Basic.Space.space_modify cur found _).1
  have rel := fun q => (Basic.Space.Regions.protectPages sp first n perm ok.2 q).2
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro page mp hm g
    rw [dst] at hm
    rcases rel page with eq | eq
    · exact ⟨mp, src.symm ▸ eq.symm.trans hm, g⟩
    · rw [eq] at hm
      obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact ⟨old, src.symm ▸ hold, g⟩
  · intro page mp p hm hb
    rw [dst] at hm
    rcases rel page with eq | eq
    · exact .inl ⟨mp, src.symm ▸ eq.symm.trans hm, hb⟩
    · rw [eq] at hm
      obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact .inl ⟨old, src.symm ▸ hold, hb⟩

private theorem breakMemStep {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (br : AddressSpace.ProgramBreak) :
    HeapMemStep k (k.modifySpace task.space fun s => { s with programBreak := br }) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst := (Basic.Space.space_modify cur found (fun s => { s with programBreak := br })).1
  have eq : Memory.space (k.modifySpace task.space fun s => { s with programBreak := br }) =
      { sp with programBreak := br } := dst
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro page mp hm g; rw [eq] at hm; exact ⟨mp, src.symm ▸ hm, g⟩
  · intro page mp p hm hb; rw [eq] at hm; exact .inl ⟨mp, src.symm ▸ hm, hb⟩

/-! ## 3. `HeapMemStep` for `brk`, anonymous `mmap`, `mprotect`, `munmap` -/

private inductive BrkEdits (sid : AddressSpaceId) : KernelData → KernelData → Prop where
  | same (k) : BrkEdits sid k k
  | split (k a n) : BrkEdits sid k (k.modifySpace sid (·.splitRange a n))
  | shrink (k a n) : BrkEdits sid k (k.unmapPages sid a n)
  | grow (k a n) : BrkEdits sid k (k.mapFreshPages sid a n ⟨true, true, false⟩)
  | setBreak (k br) : BrkEdits sid k (k.modifySpace sid fun sp => { sp with programBreak := br })
  | trans {a b c} : BrkEdits sid a b → BrkEdits sid b c → BrkEdits sid a c

private theorem BrkEdits.memOnly {sid a b} (h : BrkEdits sid a b) : MemoryOnly a b := by
  induction h with
  | trans _ _ ha hb => exact ha.trans hb
  | _ => rfl

private theorem BrkEdits.step {task k out} (path : BrkEdits task.space k out)
    (cur : k.currentTask? = some task) (present : ∃ sp, k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk (Memory.space k)) :
    HeapMemStep k out ∧ out.currentTask? = some task ∧ (∃ sp, out.space? task.space = some sp) ∧
      Basic.Space.RegionsOk (Memory.space out) := by
  induction path with
  | same => exact ⟨.refl _, cur, present, ok⟩
  | trans _ _ ab bc =>
    obtain ⟨m1, cur1, pres1, ok1⟩ := ab cur present ok
    obtain ⟨m2, cur2, pres2, ok2⟩ := bc cur1 pres1 ok1
    exact ⟨m1.trans m2, cur2, pres2, ok2⟩
  | split k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst := (Basic.Space.space_modify cur sel (·.splitRange a n)).1
    exact ⟨splitMemStep cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp.splitRange a n⟩
  | shrink k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst : Memory.space (k.unmapPages task.space a n) = sp.unmapPages a n := (Basic.Space.space_modify cur sel _).1
    exact ⟨unmapMemStep cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩,
      dst.symm ▸ ⟨unmapPages_regions_positive sp a n okSp.1 okSp.2, unmapPages_regions_ordered sp a n okSp.1 okSp.2⟩⟩
  | grow k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have sel' := (Musl.InitTls.mapFresh_current cur sel a n (⟨true, true, false⟩ : AddressSpace.Permissions)).1
    have cur' : (k.mapFreshPages task.space a n ⟨true, true, false⟩).currentTask? = some task := cur
    have dst := Basic.Space.fresh_space_eq cur sel a n ⟨true, true, false⟩
    exact ⟨freshMemStep cur sel okSp a n ⟨true, true, false⟩, cur',
      ⟨_, by simpa only [KernelData.currentSpace?, cur', Option.bind_some] using sel'⟩,
      dst.symm ▸ ⟨mapPages_regions_positive sp a _ n _ _ okSp.1 okSp.2, mapPages_regions_ordered sp a _ n _ _ okSp.1 okSp.2⟩⟩
  | setBreak k br =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst := (Basic.Space.space_modify cur sel (fun sp => { sp with programBreak := br })).1
    exact ⟨breakMemStep cur sel br, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp⟩

private def BrkFollows {α} (sid : AddressSpaceId) (body : SysM α) : Prop :=
  ∀ ctx v out, body.run ctx = .ok (v, out) → BrkEdits sid ctx.kernel out.kernel ∧ out.events = ctx.events

private theorem brkBind {α β sid} {op : SysM α} {fn : α → SysM β}
    (first : BrkFollows sid op) (rest : ∀ v, BrkFollows sid (fn v)) : BrkFollows sid (op >>= fn) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases read : op.run ctx with
  | error e => rw [read] at ran; contradiction
  | ok pair =>
    obtain ⟨v, m⟩ := pair
    rw [read] at ran
    obtain ⟨p, one⟩ := first _ _ _ read
    obtain ⟨q, two⟩ := rest _ _ _ _ ran
    exact ⟨.trans p q, two.trans one⟩

private theorem brkPure {α sid} (v : α) : BrkFollows sid (pure v) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkThrow {α sid} (e : Stop) : BrkFollows sid (throw e : SysM α) := fun _ _ _ ran => by cases ran
private theorem brkGet {sid} : BrkFollows sid (get : SysM Context) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkAnswer {sid} : BrkFollows sid readAnswer := by
  intro ctx _ _ ran; cases ctx; rename_i a _ _ _; cases a <;> cases ran; exact ⟨.same _, rfl⟩
private theorem brkMod {sid} (f : KernelData → KernelData) (valid : ∀ k, BrkEdits sid k (f k)) :
    BrkFollows sid (modifyKernel f) := fun _ _ _ ran => by cases ran; exact ⟨valid _, rfl⟩
private theorem brkIf {α sid} (p : Prop) [Decidable p] {a b : SysM α}
    (ha : BrkFollows sid a) (hb : BrkFollows sid b) : BrkFollows sid (if p then a else b) := by
  split <;> assumption

private theorem brkTask {α} {body : Task → SysM α} (path : ∀ t, BrkFollows t.space (body t))
    {ctx t v out} (cur : ctx.kernel.currentTask? = some t)
    (ran : (getCurrentTask >>= body).run ctx = .ok (v, out)) :
    BrkEdits t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  have read : getCurrentTask.run ctx = .ok (t, ctx) := by
    simp [getCurrentTask, StateT.run_bind, StateT.run_get, cur]; rfl
  rw [StateT.run_bind, read] at ran
  exact path t _ _ _ ran

set_option maxHeartbeats 2600000 in
private theorem brkEditsPath {ctx t v out} (a : Brk.Arguments) (cur : ctx.kernel.currentTask? = some t)
    (ran : (Brk.execute a).run ctx = .ok (v, out)) :
    BrkEdits t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  unfold Brk.execute at ran
  apply brkTask (ctx := ctx) (v := v) (out := out) _ cur ran
  intro task
  unfold getAddressSpace getProcess
  unfold_brk_data_checks
  repeat' first
   | apply brkIf
   | exact brkGet
   | exact brkAnswer
   | apply brkPure
   | apply brkThrow
   | exact brkMod _ (fun _ => .split ..)
   | exact brkMod _ (fun _ => .shrink ..)
   | exact brkMod _ (fun _ => .grow ..)
   | exact brkMod _ (fun _ => .setBreak ..)
   | (apply brkBind; rotate_left; intro; rotate_left)
   | dsimp (config := { failIfUnchanged := true }) only
   | split

theorem brkMemStep {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Brk.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    HeapMemStep k dest ∧ Basic.Space.RegionsOk (Memory.space dest) := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = _ at ran
  cases h : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map, h]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨v, ⟨next, left, ev, growths, cpu'⟩⟩ := pair
    obtain ⟨path, events⟩ := brkEditsPath _ (ctx := ctx) cur h
    change ev = [] at events; subst ev
    have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
    obtain ⟨ms, present, _, okNext⟩ := path.step cur ⟨_, found⟩ ok
    have good : (Outcome.returns <$> body).run ctx = .ok (.returns v, ⟨next, left, [], growths, cpu'⟩) := by
      rw [StateT.run_map, h]; rfl
    rcases runOutcome_release_every (fun _ u => HeapMemStep k u ∧ Basic.Space.RegionsOk (Memory.space u)) ⟨ms, okNext⟩ good
      (path.memOnly.noKvm clean).allKvmReferenced (by rw [present]; rfl) with ⟨_, bad⟩ | ⟨_, _, post, eq⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at eq; cases eq; exact post

theorem mmapMemStep {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (args : HeapMmapArgs raw) (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Mmap.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    HeapMemStep k dest := by
  have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  have src : Memory.space k = sp := by simp [Memory.space, sel]
  have okSp : Basic.Space.RegionsOk sp := src ▸ ok
  let a := Mmap.Arguments.decode raw
  rcases Basic.Space.mmapAnon_every k task sp raw answers cpu cur sel clean args.2.1 with ⟨_, bad⟩ | ⟨ch, done_⟩
  · rw [ran] at bad; contradiction
  rw [ran] at done_; cases done_
  obtain ⟨_, _, sharing, down⟩ := Basic.Space.anon_flags args.2.1
  unfold Mmap.effect
  split
  · exact .refl k
  cases ch with
  | failed _ _ =>
    simp only [Mmap.Choice.resolve, Effect.returning]
    split
    · exact splitMemStep cur found okSp _ _
    · exact .refl k
  | failedAfterUnmap _ _ _ =>
    simp only [Mmap.Choice.resolve]
    split
    · exact .refl k
    · exact unmapMemStep cur found okSp _ _
  | allocated addr =>
    simp only [Mmap.Choice.resolve]
    split
    · exact .refl k
    · simp only [Mmap.install, sharing, down, Bool.false_eq_true, ite_false, Effect.returning]
      exact freshMemStep cur found okSp _ _ _

theorem mprotectMemStep {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (page : HeapProtectPage k raw) (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Mprotect.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    HeapMemStep k dest := by
  have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  have src : Memory.space k = sp := by simp [Memory.space, sel]
  have okSp : Basic.Space.RegionsOk sp := src ▸ ok
  let a := Mprotect.Arguments.decode raw
  have nx : a.permissions.execute = false := by
    change (raw.arg3 &&& PROT_EXEC != 0) = false; rw [page.protection]; decide
  by_cases supported : Mprotect.supported sp a = true
  · obtain ⟨_, bad⟩ | ⟨choice, eff, eqn, done_⟩ := Basic.Space.mprotect_every k task sp raw answers cpu cur sel clean nx supported
    · rw [ran] at bad; contradiction
    subst eff; rw [ran] at done_; cases done_
    have positive : (a.length == 0) = false := by
      have : a.length = 4096 := page.length; rw [this]; rfl
    cases valid : Mprotect.validate a with
    | some _ =>
      change HeapMemStep k (Mprotect.effect k task.space sp a choice).kernel
      unfold Mprotect.effect; rw [valid]; exact .refl k
    | none =>
      obtain ⟨n, split_, _, eqn', _⟩ := Basic.Space.mprotect_normal (eff := Mprotect.effect k task.space sp a choice) rfl valid positive
      change HeapMemStep k (Mprotect.effect k task.space sp a choice).kernel
      rw [eqn']
      have ms1 := protectMemStep cur found okSp (a.address.toNat / BackingStore.pageSize) n a.permissions
      cases split_ with
      | false => exact ms1
      | true =>
        have cur' : (Mprotect.protect k task.space a n).currentTask? = some task := cur
        have found' : (Mprotect.protect k task.space a n).space? task.space =
            some (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
          Musl.Mman.modify_space_some found _
        have ok' : Basic.Space.RegionsOk (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
          okSp.protectPages _ _ _
        exact ms1.trans (splitMemStep cur' found' ok' _ _)
  · have apic := Basic.Space.apicOverlaps_noKvm clean task.space a.address.toNat (Range.byteLength a.length)
    have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨k, answers, [], none, cpu⟩ = .error .unsupported := by
      simp [Mprotect.execute, KernelData.driverProtects, apic, nx, supported, getCurrentTask, getAddressSpace,
        cur, sel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        Except.bind, Except.pure, Functor.map, StateT.map]; rfl
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu = _ at ran
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction

theorem munmapMemStep {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    HeapMemStep k dest := by
  have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  have src : Memory.space k = sp := by simp [Memory.space, sel]
  have okSp : Basic.Space.RegionsOk sp := src ▸ ok
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu cur sel clean answers with ⟨_, bad⟩ | ⟨ch, good⟩
  · rw [ran] at bad; contradiction
  rw [ran] at good; cases good
  let a := Munmap.Arguments.decode raw
  cases ch with
  | released =>
    change HeapMemStep k (Musl.Mman.Unmap.eff k task a .released).kernel
    dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
    by_cases valid : Munmap.valid a = true
    · rw [ite_eq_left valid]; exact unmapMemStep cur found okSp _ _
    · rw [ite_eq_right valid]; exact .refl k
  | failed _ _ =>
    change HeapMemStep k (Musl.Mman.Unmap.eff k task a (.failed _ _)).kernel
    dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
    by_cases valid : Munmap.valid a = true
    · rw [ite_eq_left valid]; exact splitMemStep cur found okSp _ _
    · rw [ite_eq_right valid]; exact .refl k

/-! ## 4. Direct `HeapReply` transfer (without needing `WalkState`) -/

/-- Transport every field of `KernelFacts` (except `low`, passed explicitly) across
    a `MemoryPhase` + `Update` + `FilesApart` reply step. -/
theorem kernelFacts_of_memoryPhase {l : Launch} {x z : KernelState}
    (before : KernelFacts l x) (cur : x.external.current = some l.tid)
    (mp : MemoryPhase l.tid x.external z.external)
    (upd : Update l.ports.model x.external z.external)
    (apart : Basic.Space.FilesApart z.external)
    (hasSp : ∃ sp, z.external.currentSpace? = some sp)
    (low : LaunchState.LowPages (Memory.space z.external)) :
    KernelFacts l z := by
  obtain ⟨task, ph, found, eq⟩ := mp
  have hcur : z.external.current = x.external.current := by simpa [KernelData.setTask] using congrArg KernelData.current eq
  have htasks : z.external.tasks = (x.external.setTask l.tid { task with phase := ph }).tasks := by
    simpa using congrArg KernelData.tasks eq
  have hprocs : z.external.processes = x.external.processes := by simpa [KernelData.setTask] using congrArg KernelData.processes eq
  have hopen : z.external.openFiles = x.external.openFiles := by simpa [KernelData.setTask] using congrArg KernelData.openFiles eq
  have hft : z.external.fileTables = x.external.fileTables := by simpa [KernelData.setTask] using congrArg KernelData.fileTables eq
  have hfs : z.external.fileSystem = x.external.fileSystem := by simpa [KernelData.setTask] using congrArg KernelData.fileSystem eq
  have hfsCtx : z.external.fsContexts = x.external.fsContexts := by simpa [KernelData.setTask] using congrArg KernelData.fsContexts eq
  have hsocks : z.external.sockets = x.external.sockets := by simpa [KernelData.setTask] using congrArg KernelData.sockets eq
  have hhost : z.external.hostFacts = x.external.hostFacts := by simpa [KernelData.setTask] using congrArg KernelData.hostFacts eq
  have hnotify : z.external.notifyingChild = x.external.notifyingChild := by simpa [KernelData.setTask] using congrArg KernelData.notifyingChild eq
  have hvms : z.external.drivers = x.external.drivers := by simpa [KernelData.setTask] using congrArg KernelData.drivers eq
  have htaskAt : z.external.task? l.tid = some { task with phase := ph } := by
    have h := congrArg (fun m : KernelData => m.task? l.tid) eq
    change z.external.task? l.tid = (x.external.setTask l.tid { task with phase := ph }).task? l.tid at h
    rwa [task?_setTask, ite_eq_left rfl] at h
  have hcurTask : z.external.currentTask? = some { task with phase := ph } := by
    simp [KernelData.currentTask?, hcur, cur, htaskAt]
  have hcurTaskOld : x.external.currentTask? = some task := by
    simp [KernelData.currentTask?, cur, found]
  have hcurProc : z.external.currentProcess? = x.external.currentProcess? := by
    unfold KernelData.currentProcess? KernelData.process?
    rw [hcurTask, hcurTaskOld, hprocs]; rfl
  have hcurFt : z.external.currentFileTable? = x.external.currentFileTable? := by
    unfold KernelData.currentFileTable? KernelData.fileTable?
    rw [hcurTask, hcurTaskOld, hft]; rfl
  have hcurFs : z.external.currentFsContext? = x.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?
    rw [hcurTask, hcurTaskOld, hfsCtx]; rfl
  have hdesc (fd : DescriptorNumber) : descriptorFile? z l.tid fd = descriptorFile? x l.tid fd := by
    unfold descriptorFile?
    rw [htaskAt, found]
    simp only [KernelData.fileTable?, hft, hopen]; rfl
  have hnoKvm : NoKvm z.external := by
    refine ⟨?_, ?_⟩
    · intro id d hd; exact before.noKvm.files id d (hopen ▸ hd)
    · rw [hvms]; exact before.noKvm.vms
  have hnoHandler : ∀ tid' a, ¬ HandlerAt z.external tid' a := by
    rintro tid' a ⟨u, proc, sig, hu, hproc, h1, h2, h3⟩
    have hu' : (x.external.setTask l.tid { task with phase := ph }).task? tid' = some u := by
      unfold KernelData.task?; rwa [← htasks]
    rw [task?_setTask] at hu'
    have hproc' : x.external.process? u.process = some proc := by
      unfold KernelData.process? at hproc ⊢; rwa [← hprocs]
    by_cases htid : l.tid = tid'
    · subst tid'; rw [ite_eq_left rfl] at hu'; cases hu'
      exact before.noHandler l.tid a ⟨task, proc, sig, found, hproc', h1, h2, h3⟩
    · rw [ite_eq_right htid] at hu'
      exact before.noHandler tid' a ⟨u, proc, sig, hu', hproc', h1, h2, h3⟩
  have hspace : ∃ sp, z.external.currentSpace? = some sp ∧ Basic.Space.RegionsOk sp := by
    obtain ⟨sp, hsp⟩ := hasSp
    exact ⟨sp, hsp, by simpa [Memory.space, hsp] using upd.ordered⟩
  have hproc : ∃ proc, z.external.currentProcess? = some proc := by
    rw [hcurProc]; exact before.process
  have hquiet : Quiet z.external :=
    (before.quiet.setTask l.tid ((before.quiet l.tid task found).withPhase ph)).of_tasks htasks
  have hstaged : LaunchState.Staged z.external l.tid := by
    obtain ⟨prior, proc, one, group, sig⟩ := before.staged
    obtain rfl := Option.some.inj (one.found.symm.trans found)
    refine ⟨{ prior with phase := ph }, proc, ⟨htaskAt, ?_, ?_, one.robust, one.outsideInit, ?_,
      one.modeled, one.external, hnotify.trans one.notifying, one.zombies.of_processes hprocs⟩, group, sig⟩
    · unfold KernelData.process?; rw [hprocs]; exact one.group
    · rw [htasks]; exact toList_setTask_alone one.alone
    · unfold KernelData.childrenOf; rw [hprocs]; exact one.children
  refine ⟨⟨hnoKvm, hnoHandler, hspace, hproc, upd.allocated.files, upd.allocated.mapped, apart⟩,
    ?_, ?_, ?_, before.dataLimit.of_currentProcess hcurProc, ?_, ?_, hfs.trans before.fileSystem,
    ?_, ?_, hstaged, low, hquiet⟩
  · simpa [armedCount, armedTimers, hopen] using before.armedBound
  · intro fd f st dl hfd htg; exact before.timers fd f st dl ((hdesc fd).symm.trans hfd) htg
  · intro u hu; obtain rfl := Option.some.inj (htaskAt.symm.trans hu); exact before.taskProcess task found
  · rw [hcurProc]; exact before.nofileLimit
  · rw [hcurFs]; exact before.fsContext
  · rw [hhost]; exact before.idsMapped
  · intro id; unfold KernelData.socket?; rw [hsocks]; exact before.socketAbsent id

/-- Direct `HeapReply` transfer at an accepted reply step, producing `MemoryPhase`,
    `Update`, `FilesApart`, `Safe`, `PipeFrame`, `HeapMemStep`, and a selected space
    (everything needed for `KernelFacts` except `LowPages.header`). -/
theorem heapReplyCore {l : Launch} {f : Sym} {site cont : Nat} {stack : List (Frame KernelData)}
    {regs : Regs} {x y : LinuxUserProofs.VM.State image} {answers : List Syscalls.Answer} {u : Thread KernelData}
    {sel : Option Tid}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x l.tid f site cont stack regs)
    (safe : Safe l.initial x.machine l.tid l.ports) (pipe : PipeFrame l x.machine)
    (spaceFacts : SpaceFacts l.ports.model x.machine.external) (apart0 : Basic.Space.FilesApart x.machine.external)
    (readyQ : CurrentQuiet x.machine.external) (clean : NoKvm x.machine.external)
    (reply : HeapReply sel (x.machine, .reply answers))
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (runY : Running y l.tid u) :
    MemoryPhase l.tid x.machine.external y.machine.external ∧
      Update l.ports.model x.machine.external y.machine.external ∧
      Basic.Space.FilesApart y.machine.external ∧
      Safe l.initial y.machine l.tid l.ports ∧
      PipeFrame l y.machine ∧
      HeapMemStep x.machine.external y.machine.external ∧
      ∃ sp, y.machine.external.currentSpace? = some sp := by
  obtain ⟨task, sp, curTask, curSp⟩ := pending_space ag pend
  obtain ⟨saved, sys, found, pending, _⟩ := pend.entry
  have finish {num check val dest}
      (replied : Musl.CallReplied x.machine (.reply answers) num check val dest)
      (transfer : ∀ raw, check raw →
        Syscalls.execute x.machine.external num raw answers profileCpu = .ok ⟨.returns val, dest, []⟩ →
        MemoryOnly x.machine.external dest ∧
        Update l.ports.model x.machine.external dest ∧
        (Basic.Space.FilesApart x.machine.external → Basic.Space.FilesApart dest) ∧
        HeapMemStep x.machine.external dest) :
      MemoryPhase l.tid x.machine.external y.machine.external ∧
        Update l.ports.model x.machine.external y.machine.external ∧
        Basic.Space.FilesApart y.machine.external ∧
        Safe l.initial y.machine l.tid l.ports ∧
        PipeFrame l y.machine ∧
        HeapMemStep x.machine.external y.machine.external ∧
        ∃ sp', y.machine.external.currentSpace? = some sp' := by
    obtain ⟨raw, ok, execute⟩ := raw_of_record pend replied
    obtain ⟨mem, rawUpd, apartFn, ms⟩ := transfer raw ok (execute saved sys found pending).2
    obtain ⟨_, _, phase⟩ := settled_memory pend go runY readyQ (fun t e h p => (execute t e h p).1) mem
    obtain ⟨frame, apart'⟩ := rawUpd.afterPhase (mem.fields.1.trans pend.current) phase
    have mp := MemoryPhase.ofReply mem phase
    have msFinal := ms.trans (HeapMemStep.of_phase (mem.fields.1.trans pend.current) phase)
    have old : MappedOnly x.machine x.machine l.tid l.ports.model := fun t q ht hq =>
      ⟨(safe.mapped t q ht hq).1, fun _ m hm ex => ⟨t, q, m, ht, hq, hm, ex⟩⟩
    have hsp : x.machine.external.space? task.space = some sp := by
      simpa only [KernelData.currentSpace?, curTask, Option.bind_some] using curSp
    have htaskFound : x.machine.external.task? l.tid = some task := by
      simpa only [KernelData.currentTask?, pend.current, Option.bind_some] using curTask
    have maps := frame.toMemoryReply.mappedOnly old pend.current runY.current ⟨task, sp, htaskFound, hsp⟩
    have pipe' := mp.pipe pipe
    obtain ⟨saved', ph', source', hz'⟩ := mp
    obtain ⟨after_, there, user⟩ := runY.user
    have safe' := BuildTokenizerSampler.safeAtPhase source' hz' ⟨after_, there, .inl user⟩ frame.files maps safe
    have agY := ag.of_step instrs.runRule go
    obtain ⟨⟨sid, _, allSp⟩, _, _⟩ := agY.machine ⟨l.tid, _, runY.position⟩
    obtain ⟨t', ht', hsid⟩ := allSp l.tid _ runY.position
    have hasSp : ∃ sp', y.machine.external.currentSpace? = some sp' := by
      -- `agY.machine` gives `code : CodeInSpace` -> `∃ sp', y.machine.external.space? sid = some sp'`
      obtain ⟨⟨sid0, codeIn, allSp0⟩, _, _⟩ := agY.machine ⟨l.tid, _, runY.position⟩
      obtain ⟨sp', hsp', _⟩ := codeIn
      obtain ⟨t0, ht0, hsid0⟩ := allSp0 l.tid _ runY.position
      exact ⟨sp', by simp [KernelData.currentSpace?, KernelData.currentTask?, runY.current, ht0, hsid0, hsp']⟩
    exact ⟨⟨saved', ph', source', hz'⟩, frame, apart' (apartFn apart0), safe', pipe', msFinal, hasSp⟩
  obtain ⟨v, k, b | m | p | u_⟩ := reply.returnedAtSite
  · exact finish b fun _ _ ran =>
      let ⟨u1, a1⟩ := Calls.AllocatorReplies.brk curTask curSp clean spaceFacts ran
      ⟨brkFrame curTask clean ran, u1, a1, (brkMemStep curTask curSp clean spaceFacts.ordered ran).1⟩
  · exact finish m fun _ args ran =>
      let ⟨u1, a1⟩ := Calls.AllocatorReplies.mmap curTask curSp clean args spaceFacts ran
      ⟨anonFrame curTask curSp clean args.2.1 ran, u1, a1, mmapMemStep curTask curSp clean args spaceFacts.ordered ran⟩
  · exact finish p fun _ page ran =>
      let ⟨u1, a1⟩ := Calls.AllocatorReplies.mprotect curTask curSp clean page spaceFacts ran
      ⟨protectFrame curTask curSp clean page.protection ran, u1, a1, mprotectMemStep curTask curSp clean page spaceFacts.ordered ran⟩
  · exact finish u_ fun _ _ ran =>
      let ⟨u1, a1⟩ := Calls.AllocatorReplies.munmapUpdate curTask curSp clean spaceFacts ran
      ⟨unmapFrame curTask curSp clean ran, u1, a1, munmapMemStep curTask curSp clean spaceFacts.ordered ran⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.MemStep
