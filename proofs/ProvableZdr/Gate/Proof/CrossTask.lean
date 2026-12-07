import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.StackGrowthMerge
import LinuxUserProofs.VM.GrowingStacks
import LinuxUserProofs.VM.ArchPrctl
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.ExitStaged
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.SegmentLayout
-- Reuse Fork's `Clone.execute.eq_1`; regenerating it here conflicts with any module importing both.
import ProvableZdr.Gate.Contracts.Launch.Fork

import LinuxUserProofs.VM.Timer
import LinuxUserProofs.Process.SocketProjection
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.LoadInit
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Byte addresses in the measured loader's private BSS segment. -/
abbrev Pid1BssAddress (addr : Nat) : Prop :=
  0x408000 ≤ addr ∧ addr - 0x408000 < 0x14c728

theorem bssBacking {h s w addr} (inv : Invariant installed h s w) (range : Pid1BssAddress addr) :
    ∃ parent pm pb, s.external.space? ⟨0⟩ = some parent ∧
      parent.mappingAt? addr = some pm ∧ pm.backing = some pb ∧
      pm.kind = .privateAnonymous ∧ pb < s.external.backing.nextPage ∧
      pb ∉ s.external.fileSystem.pages := by
  let bss : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have inside : addr - 0x408000 < bss.memsz := range.2
  have machine := inv.endpoint.refined.machine
  obtain ⟨parent, pm, pb, space, mapped, back, perms, bound, _⟩ :=
    machine.images.segment member inside
  rw [show bss.vaddr + (addr - 0x408000) = addr from Nat.add_sub_of_le range.1] at mapped
  have writable : pm.permissions.write = true := by rw [perms]; decide
  exact ⟨parent, pm, pb, space, mapped, back,
    machine.privateWrites.anonymous parent space addr pm mapped writable, bound,
    machine.privateWrites.disjoint parent space addr pm pb mapped writable back⟩

/-- One iteration of the fold in `AddressSpace.duplicate`. -/
private def duplicateEntry (space : AddressSpace) (acc : AddressSpace × BackingStore)
    (x : Nat × AddressSpace.Page) : AddressSpace × BackingStore :=
  let (child, store) := acc
  let (page, data) := x
  Id.run do
    let some (_, region) := space.region? page | return (child, store)
    let some source := data.backing | return (child, store)
    match region.kind, data.fileState with
    | .sharedAnonymous, _ | .sharedFile .., _ | .privateFile _, .file => return (child, store)
    | _, _ =>
      let (target, store) := store.allocate
      let store := if region.wipeOnFork then store.clearPages target 1
        else store.copyPage source target
      return ({ child with pages := child.pages.insert page { data with backing := some target } }, store)

private theorem mappingEntry {sp : AddressSpace} {a m} (mapped : sp.mappingAt? a = some m) :
    ∃ data start region, sp.pages[a / BackingStore.pageSize]? = some data ∧
      sp.region? (a / BackingStore.pageSize) = some (start, region) ∧
      m = region.mapping (a / BackingStore.pageSize - start) data := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨data, hd, ⟨start, region⟩, hr, rfl⟩ := mapped
  exact ⟨data, start, region, hd, hr, rfl⟩

/-- No resident page table entry refers to the given backing identity. -/
def OmitsBacking (space : AddressSpace) (pb : Nat) : Prop :=
  ∀ q : Nat, (space.pages[q]?).bind (·.backing) ≠ some pb

theorem OmitsBacking.mapping {space a cm pb} (omits : OmitsBacking space pb)
    (mapped : space.mappingAt? a = some cm) : cm.backing ≠ some pb := by
  obtain ⟨data, _, _, hd, _, rfl⟩ := mappingEntry mapped
  change data.backing ≠ some pb
  simpa only [hd, Option.bind_some] using omits (a / BackingStore.pageSize)

open LinuxUserProofs Loader in
private theorem segments_nextPage_le (program : Executable) (segments : List LoadSegment)
    (img : Loader.Image) : img.backing.nextPage ≤ (segments.foldl (mapSegment program) img).backing.nextPage := by
  induction segments generalizing img with
  | nil => exact Nat.le_refl _
  | cons segment rest ih => exact Nat.le_trans (VM.mapSegment_nextPage_le program img segment) (ih _)

open LinuxUserProofs Loader in
/-- The image maps the executable's segments, then the interpreter's (`Layout.image` on lean-x86),
all onto fresh pages, so no page of it is backed below the old cursor. -/
theorem execImage_omitsBacking (layout : Layout) (program : Executable) (input : Loader.Input)
    (choice : Choice) (backing : BackingStore) (file : Option FileId) (interpreter : Option Interpreter) {pb}
    (old : pb < backing.nextPage) :
    OmitsBacking (layout.image program input choice backing file interpreter).space pb := by
  intro q hit
  unfold Layout.image at hit
  dsimp only at hit
  have stackBound : ∀ (start count : Nat) perm runs kind down,
      pb < (mapFresh ({ backing } : Loader.Image) start count perm runs kind down).backing.nextPage := by
    intros
    rw [VM.mapFresh_nextPage]
    exact Nat.lt_of_lt_of_le old (Nat.le_add_right _ _)
  have main : ((program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice)))
      (mapFresh ({ backing } : Loader.Image) layout.bottom ((layout.top - layout.bottom) / pageSize)
        { read := true, write := true, execute := program.executableStack }
        ((([(input.execfn, layout.execfn)] ++ input.envp.zip layout.envp ++ layout.arguments.zip layout.argv).map
            fun (string, address) => (address - layout.bottom, string ++ [0])) ++
          [(layout.platform - layout.bottom, platformName ++ [0]), (layout.random - layout.bottom, choice.random),
            (layout.stackPointer - layout.bottom, layout.table.flatMap word)]) (growsDown := true))).space.pages[q]?).bind
        (·.backing) = some pb → False := by
    intro hit
    rw [← List.foldl_map] at hit
    have stack := VM.foldl_low_backing program _ _ q pb (stackBound _ _ _ _ _ _) hit
    have absent := VM.mapFresh_low_backing _ _ _ _ _ _ _ q pb old stack
    change (none : Option Nat) = some pb at absent
    contradiction
  cases interpreter with
  | none => exact main hit
  | some i =>
    dsimp only [Option.elim] at hit
    rw [← List.foldl_map (f := fun segment : LoadSegment => segment.shift (choice.interpreterBias.getD 0))] at hit
    refine main (VM.foldl_low_backing i.elf _ _ q pb ?_ hit)
    rw [← List.foldl_map]
    exact Nat.lt_of_lt_of_le (stackBound _ _ _ _ _ _) (segments_nextPage_le program _ _)

/-- Backing exclusion for a single space table slot, including an absent slot. -/
def SpaceOmits (k : KernelData) (id : AddressSpaceId) (pb : Nat) : Prop :=
  ∀ sp, k.space? id = some sp → OmitsBacking sp pb

private theorem copyFilePages_fs (k : KernelData) (slot : AddressSpaceId) (addr len : Nat) :
    (k.copyFilePages slot addr len).fileSystem = k.fileSystem := by
  have loop (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go slot s page n).fileSystem = s.fileSystem := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      rw [ih]
      cases got : s.copyFilePage slot page with
      | none => rfl
      | some u =>
        unfold KernelData.copyFilePage at got
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
        obtain ⟨_, _, ⟨_,_⟩, _, rfl⟩ := got
        rfl
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact loop _ _ _

section Brk
open Syscalls
variable {α β : Type}

private def Keeps (P : KernelData → Prop) (m : SysM α) : Prop :=
  ∀ c v u, P c.kernel → m.run c = .ok (v,u) → P u.kernel

private theorem keeps_bind {P : KernelData → Prop} {m : SysM α} {f : α → SysM β}
    (first : Keeps P m) (later : ∀ x, Keeps P (f x)) : Keeps P (m >>= f) := by
  intro c v u ok ran
  change ((m.run c).bind fun x => (f x.1).run x.2) = _ at ran
  cases h : m.run c with
  | error e => simp [h, Except.bind] at ran
  | ok pair =>
    exact later pair.1 _ _ _ (first _ _ _ ok h) (by simpa [h, Except.bind] using ran)

private theorem keeps_if {P : KernelData → Prop} (cond : Prop) [Decidable cond] {a b : SysM α}
    (yes : Keeps P a) (no : Keeps P b) : Keeps P (if cond then a else b) := by
  split <;> assumption

private theorem keeps_pure (P : KernelData → Prop) (x : α) : Keeps P (pure x) := by
  intro c v u ok ran
  cases ran
  exact ok

private theorem keeps_throw (P : KernelData → Prop) (e : Stop) : Keeps P (throw e : SysM α) := by
  intro c v u ok ran
  contradiction

private theorem keeps_get (P : KernelData → Prop) : Keeps P get := by
  intro c v u ok ran
  cases ran
  exact ok

private theorem keeps_readAnswer (P : KernelData → Prop) : Keeps P readAnswer := by
  intro c v u ok ran
  unfold readAnswer at ran
  cases a : c.answers with
  | nil =>
    simp only [StateT.run_bind, StateT.run_get, a, pure_bind] at ran
    contradiction
  | cons x xs =>
    simp only [StateT.run_bind, StateT.run_get, a, pure_bind, StateT.run_set, StateT.run_pure] at ran
    cases ran
    exact ok

private theorem keeps_modifyKernel {P : KernelData → Prop} (f : KernelData → KernelData)
    (safe : ∀ k, P k → P (f k)) : Keeps P (modifyKernel f) := by
  intro c v u ok ran
  cases ran
  exact safe _ ok

set_option maxHeartbeats 4000000 in
open Syscalls.Memory in
private theorem brkKeeps (P : KernelData → Prop) (args : Brk.Arguments)
    (region : ∀ slot start count, Keeps P (modifyKernel fun k => k.modifySpace slot (·.splitRange start count)))
    (unmap : ∀ slot start count, Keeps P (modifyKernel fun k => k.unmapPages slot start count))
    (fresh : ∀ slot start count perm, Keeps P (modifyKernel fun k => k.mapFreshPages slot start count perm))
    (heap : ∀ slot brk, Keeps P (modifyKernel fun k => k.modifySpace slot (fun sp => {sp with programBreak := brk}))) :
    Keeps P (Brk.execute args) := by
  unfold Brk.execute
  repeat' first
    | apply keeps_pure
    | apply keeps_throw
    | apply keeps_get
    | apply keeps_readAnswer
    | apply region
    | apply unmap
    | apply fresh
    | apply heap
    | apply keeps_if
    | refine keeps_bind ?_ (fun x => ?_)
    | unfold getCurrentTask
    | unfold getAddressSpace
    | unfold getProcess
    | dsimp only
    | split

private def MemoryCallTables (base k : KernelData) : Prop :=
  k.tasks = base.tasks ∧ k.current = base.current ∧ k.openFiles = base.openFiles ∧
  k.drivers.kvm = base.drivers.kvm ∧ base.backing.nextPage ≤ k.backing.nextPage

open Syscalls.Memory in
private theorem brkTables {c u : Context} {args v} (ran : (Brk.execute args).run c = .ok (v,u)) :
    MemoryCallTables c.kernel u.kernel := by
  have kept : Keeps (MemoryCallTables c.kernel) (Brk.execute args) := by
    apply brkKeeps
    · intro slot start count; exact keeps_modifyKernel _ (fun _ h => h)
    · intro slot start count; exact keeps_modifyKernel _ (fun _ h => h)
    · intro slot start count perm
      apply keeps_modifyKernel
      intro k h
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,Nat.le_trans h.2.2.2.2 (Nat.le_add_right _ _)⟩
    · intro slot heap; exact keeps_modifyKernel _ (fun _ h => h)
  exact kept _ _ _ ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩ ran
end Brk

/-- Every state exposed by classification is the generated successor itself. -/
theorem classify_state {tid s} :
    match Attempt.classify tid s with
    | .completed u | .syscall u | .trap _ u => u = s
    | _ => True := by
  generalize eq : Attempt.classify tid s = result
  unfold Attempt.classify at eq
  repeat' first | split at eq | (cases eq <;> first | rfl | trivial)

/-- The predicate is required of each CPU state returned to the engine. -/
def AttemptPost (Q : KernelData → Prop) : Attempt.Result → Prop
  | .completed s | .syscall s | .trap _ s => Q s.external
  | _ => True

/-- Unary induction over all retries of an instruction, including exhausted fuel. -/
theorem attemptPost_restart {Q : KernelData → Prop} (p : Machine.Platform) (tid : Tid)
    (tsc : BitVec 64) (present : Bool) (acc : Attempt.Accelerators)
    (pass : ∀ (s u : KernelState) (bits : List Bool), Q s.external →
      letI : X86.Machine.Bindings := { p.bindings with timestamp := fun {_} => ⟨pure tsc⟩ }
      X86.Machine.step {s with oracle := .ofList bits} (Attempt.translation present)
        Attempt.delivery (acc s present) = some (.next u) → Q u.external)
    (copy : ∀ k trap u, Q k → Attempt.repairWrite? k tid trap = some u → Q u)
    (grow : ∀ k trap fails u, Q k → Attempt.growStack? k tid trap fails = some u → Q u)
    (fuel : Nat) (fails : Option Nat) (bits : List Bool) (s : KernelState) (pre : Q s.external) :
    AttemptPost Q (Attempt.runRestarting p tid tsc present fails acc fuel bits s) := by
  induction fuel generalizing fails bits s with
  | zero => trivial
  | succ fuel ih =>
    unfold Attempt.runRestarting
    split
    · trivial
    split <;> try trivial
    rename_i u step
    have post := pass s u bits pre step
    have cls := classify_state (tid := tid) (s := u)
    generalize eq : Attempt.classify tid u = r at cls ⊢
    cases r <;> simp only at cls ⊢
    case completed v => exact cls ▸ post
    case syscall v => exact cls ▸ post
    case reject => trivial
    case gap => trivial
    case trap trap v =>
      subst v
      split
      · apply ih
        exact copy _ _ _ post (by assumption)
      · split
        · apply ih
          exact grow _ _ _ _ post (by assumption)
        · exact post

/-- The projection of one generated invocation needed between instruction retries.
The allocation cursor bounds the cleanup page even in intermediate fault states. -/
structure GeneratedMemoryFrame (k u : KernelData) : Prop where
  spaces : u.spaces = k.spaces
  taskSpace : ∀ tid t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.space = t.space
  cursor : k.backing.nextPage ≤ u.backing.nextPage

/-- Locality of a single generated processor pass, before classification or repair. -/
def GeneratedPassFrame (p : Machine.Platform) (inputs : StepInputs) (acc : Attempt.Accelerators) : Prop :=
  ∀ (s u : KernelState) (bits : List Bool),
    letI : X86.Machine.Bindings := { p.bindings with timestamp := fun {_} => ⟨pure inputs.tsc⟩ }
    X86.Machine.step {s with oracle := .ofList bits} (Attempt.translation inputs.pageFaultPresent)
      Attempt.delivery (acc s inputs.pageFaultPresent) = some (.next u) →
      GeneratedMemoryFrame s.external u.external

open Signal.Frame

open Syscalls
private theorem pauseDispatchResult {k tid task entry raw answers cpu r}
    (selected : k.current = some tid)
    (caller : k.currentTask? = some task) (pending : task.phase = .syscall entry)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    r.kernel = k.setTask tid {task with phase := .blocked entry .pause} ∧ r.outcome = .blocked := by
  have site : catalog.lookup (34 : BitVec 64) = some (fun _ => Pause.execute) := rfl
  unfold Syscalls.execute at ran
  rw [site] at ran
  let c : Context := {kernel := k, answers, cpu}
  let last := {c with kernel := k.setTask tid {task with phase := .blocked entry .pause}}
  have ev : Pause.execute.run c = .ok (.blocked, last) := by
    simp only [Pause.execute, block, getSyscallEntry, getCurrentTask, modifyCurrentTask,
      getCurrent, modifyKernel, setKernel, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, c, selected, caller, pending]
    rfl
  have endBody : (withDriverReleaseOnReturn Pause.execute).run c = .ok (.blocked, last) := by
    simp only [withDriverReleaseOnReturn, StateT.run_bind, ev]
    rfl
  unfold runOutcome at ran
  change (do
    let (out, ctx) ← (withDriverReleaseOnReturn Pause.execute).run c
    if !ctx.answers.isEmpty then throw (Stop.input .extra)
    pure (⟨out, ctx.kernel, ctx.events⟩ : Result)) = _ at ran
  rw [endBody] at ran
  cases answers <;> simp [c, last, bind, Except.bind, pure, Except.pure] at ran
  cases ran
  exact ⟨rfl,rfl⟩

/-- Every currently visible task had the same space ID at instruction entry. -/
def TaskSpaceOrigins (initial now : KernelData) : Prop :=
  ∀ tid t, now.task? tid = some t → ∃ old, initial.task? tid = some old ∧ old.space = t.space

private theorem origins_modify {s u} (frame : TaskSpaceOrigins s u) (tid : Tid)
    (f : Task → Task) (keeps : ∀ t, (f t).space = t.space) :
    TaskSpaceOrigins s (u.modifyTask tid f) := by
  intro i v found
  change (u.tasks.modify tid f)[i]? = some v at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i cmp
    have sameId : tid = i := by simpa using cmp
    subst tid
    cases h : u.tasks[i]? with
    | none => simp [h] at found
    | some t =>
      simp only [h, Option.map_some, Option.some.injEq] at found
      subst v
      obtain ⟨o, prior, same⟩ := frame i t h
      exact ⟨o, prior, same.trans (keeps t).symm⟩
  · exact frame _ _ found

private theorem origins_copy {s k tid trap u} (frame : TaskSpaceOrigins s k)
    (repair : Attempt.repairWrite? k tid trap = some u) : TaskSpaceOrigins s u := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at repair
  obtain ⟨_, _, t, _, m, _, _, _, c, got, eq⟩ := repair
  cases eq
  apply origins_modify _ tid (fun t => {t with phase := .user}) (fun _ => rfl)
  unfold KernelData.copyFilePage at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
  obtain ⟨sp, _, pair, _, rfl⟩ := got
  exact frame

private theorem origins_grow {s k tid trap fails u} (frame : TaskSpaceOrigins s k)
    (growth : Attempt.growStack? k tid trap fails = some u) : TaskSpaceOrigins s u := by
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at growth
  obtain ⟨_, _, task, _, outcome⟩ := growth
  split at outcome <;> try contradiction
  cases outcome
  apply origins_modify _ tid (fun t => {t with phase := .user}) (fun _ => rfl)
  unfold StackGrowth.grow
  split <;> exact frame

theorem taskSpaceOrigins_attemptRun {k : KernelState} {tid}
    (p : Machine.Platform) (task : KernelData.UserExecution k.external tid)
    (inputs : StepInputs) (acc : Attempt.Accelerators)
    (pass : GeneratedPassFrame p inputs acc) :
    AttemptPost (TaskSpaceOrigins k.external) (Attempt.run p k task inputs acc) := by
  unfold Attempt.run
  split
  · trivial
  apply attemptPost_restart
  · intro s u bits pre step i v found
    obtain ⟨mid, was, same⟩ := (pass _ _ _ step).taskSpace i v found
    obtain ⟨old, start, eq⟩ := pre i mid was
    exact ⟨old, start, eq.trans same⟩
  · intro _ _ _ old h
    exact origins_copy old h
  · intro _ _ _ _ old h
    exact origins_grow old h
  · exact fun _ t h => ⟨t,h,rfl⟩
/-- Strong induction predicate for the fixed loader backing. It covers raw page
entries even when the region containing them is temporarily inaccessible. -/
structure PeerPagesOmit (k : KernelData) (pb : Nat) : Prop where
  peer : ∀ tid t, tid ≠ pid1 → k.task? tid = some t →
    t.space ≠ ⟨0⟩ ∧ SpaceOmits k t.space pb

theorem PeerPagesOmit.boot {b s} (loaded : sBoot installed gateElf b = some s) (pb) :
    PeerPagesOmit s.external pb := by
  constructor
  intro tid t other found
  exact (other ((ProcessDomain.boot loaded).onlyTask _ _ found)).elim

local macro "frameBody" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Signal.Frame `LinuxUser.Signal.Frame.deliverFrame))


private theorem bindSuccess {α β} {x : SysM α} {f : α → SysM β} {ctx last value}
    (ok : (x >>= f).run ctx = .ok (value,last)) :
    ∃ v mid, x.run ctx = .ok (v,mid) ∧ (f v).run mid = .ok (value,last) := by
  rw [StateT.run_bind] at ok
  cases eq : x.run ctx with
  | error err => rw [eq] at ok; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    exact ⟨v,mid,rfl,by rwa [eq] at ok⟩

private theorem effectResult {e : Syscalls.Effect} {c last : Context} {v}
    (ran : (applyEffect e).run c = .ok (v,last)) : last.kernel = e.kernel := by
  cases ran
  rfl

open Memory in
theorem munmap_result_at {P : KernelData → Prop} {c last : Context} {v args}
    (effect : ∀ (t : Task) sp choice, c.kernel.currentTask? = some t → P (Munmap.effect c.kernel t.space (space := sp) args choice).kernel)
    (ran : (Munmap.execute args).run c = .ok (v,last)) : P last.kernel := by
  unfold Munmap.execute at ran
  cases tagged : Munmap.validOnlyUntagged args
  case true =>
    simp [tagged, throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, bind, StateT.bind,
      Except.bind] at ran
  simp only [tagged, Bool.false_eq_true, ite_false, ↓reduceIte] at ran
  cases ht : c.kernel.currentTask? with
  | none => simp [getCurrentTask, StateT.run_bind, StateT.run_get, ht, pure_bind] at ran; contradiction
  | some t =>
    cases hs : c.kernel.currentSpace? with
    | none => simp [getCurrentTask, getAddressSpace, StateT.run_bind, StateT.run_get, ht, hs, pure_bind] at ran; contradiction
    | some sp =>
      simp only [getCurrentTask, getAddressSpace, StateT.run_bind, StateT.run_get, ht, hs,
        StateT.run_pure, pure_bind] at ran
      cases h : (Munmap.Choice.read sp args).run c with
      | error e => rw [h] at ran; contradiction
      | ok pair =>
        obtain ⟨choice,ctx⟩ := pair
        rw [h] at ran
        dsimp only [bind, Except.bind] at ran
        repeat' first | contradiction | (rw [effectResult ran]; exact effect t sp _ ht) | split at ran

open Memory in
private theorem munmapResultWith {P : KernelData → Prop} {c last : Context} {v args}
    (effect : ∀ slot sp choice, P (Munmap.effect c.kernel slot (space := sp) args choice).kernel)
    (ran : (Munmap.execute args).run c = .ok (v,last)) : P last.kernel :=
  munmap_result_at (fun t sp choice _ => effect t.space sp choice) ran

open Memory in
theorem mprotect_result_at {P : KernelData → Prop} {c last : Context} {v args}
    (effect : ∀ (t : Task) sp choice, c.kernel.currentTask? = some t → P (Mprotect.effect c.kernel t.space sp args choice).kernel)
    (ran : (Mprotect.execute args).run c = .ok (v,last)) : P last.kernel := by
  unfold Mprotect.execute at ran
  cases ht : c.kernel.currentTask? with
  | none => simp [getCurrentTask, StateT.run_bind, StateT.run_get, ht, pure_bind] at ran; contradiction
  | some t =>
    cases hs : c.kernel.currentSpace? with
    | none => simp [getCurrentTask, getAddressSpace, StateT.run_bind, StateT.run_get, ht, hs, pure_bind] at ran; contradiction
    | some sp =>
      simp only [getCurrentTask, getAddressSpace, StateT.run_bind, StateT.run_get, ht, hs,
        StateT.run_pure, pure_bind] at ran
      split at ran <;> try contradiction
      split at ran <;> try contradiction
      split at ran <;> try contradiction
      obtain ⟨choice,ctx,_,acted⟩ := bindSuccess ran
      rw [effectResult acted]
      exact effect t sp choice ht

open Memory in
private theorem mprotectResultWith {P : KernelData → Prop} {c last : Context} {v args}
    (effect : ∀ slot sp choice, P (Mprotect.effect c.kernel slot sp args choice).kernel)
    (ran : (Mprotect.execute args).run c = .ok (v,last)) : P last.kernel :=
  mprotect_result_at (fun t sp choice _ => effect t.space sp choice) ran

open Memory in
private theorem anonMmapResultWith {P : KernelData → Prop} {c last : Context} {args : Mmap.Arguments} {v}
    (anon : args.hasFlag Mmap.Arguments.MAP_ANONYMOUS = true)
    (supported : Mmap.supported args = true ∨ Mmap.growsDownSupported args = true)
    (effect : ∀ slot sp (choice : Mmap.Choice sp c.kernel.placementFloor args (Mmap.Form.ofAnonymous args)),
      P (Mmap.effect c.kernel slot sp args choice).kernel)
    (ran : (Mmap.execute args).run c = .ok (v,last)) : P last.kernel := by
  unfold Mmap.execute at ran
  cases ht : c.kernel.currentTask? with
  | none => simp [getCurrentTask, StateT.run_bind, StateT.run_get, ht, pure_bind] at ran; contradiction
  | some t =>
    simp only [getCurrentTask, StateT.run_bind, StateT.run_get, StateT.run_pure, ht, pure_bind] at ran
    split at ran <;> try contradiction
    simp only [anon, Bool.not_true, Bool.false_eq_true, ite_false] at ran
    rcases supported with valid | valid
    all_goals
      simp only [valid, Bool.not_true, Bool.false_eq_true, ite_false] at ran
      try split at ran
    all_goals
      cases hs : c.kernel.currentSpace? with
      | none => simp [getAddressSpace, StateT.run_bind, StateT.run_get, hs, pure_bind] at ran; contradiction
      | some sp =>
        simp only [getAddressSpace, StateT.run_bind, StateT.run_get, StateT.run_pure, hs, pure_bind] at ran
        cases got : (Mmap.Choice.read sp c.kernel.placementFloor args (Mmap.Form.ofAnonymous args)).run c with
        | error err => rw [got] at ran; contradiction
        | ok pair =>
          obtain ⟨choice, mid⟩ := pair
          rw [got] at ran
          dsimp only [bind, Except.bind] at ran
          rw [effectResult ran]
          exact effect t.space sp choice

local macro "idWrites" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Rseq `LinuxUser.Rseq.writeIdFields))

local macro "refreshFault" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Rseq `LinuxUser.Rseq.faultStop))


private def pageView (k : KernelData) := (k.spaces,k.backing.nextPage)

private theorem forIn_preserves {α β γ : Type} (read : β → γ)
    (step : α → β → Id (ForInStep β))
    (kept : ∀ a b, (match step a b with | .done b' | .yield b' => read b') = read b)
    (xs : List α) (b : β) : read (forIn xs b step : Id β) = read b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    have h := kept a b
    simp only [List.forIn_cons]
    cases e : step a b with
    | done v => change read v = read b; simpa only [e] using h
    | yield v => exact (ih v).trans (by simpa only [e] using h)

private theorem retarget_view (k : KernelData) (i : Tid) (task : Task) (mask : BitVec 64) :
    pageView (k.retargetSignals i task mask) = pageView k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply forIn_preserves (fun (b : BitVec 64 × KernelData) => pageView b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        rfl
      · simp only [ite_eq_right wake]; rfl

private theorem beginThread_view (k : KernelData) i t status entered :
    pageView (Syscalls.Exit.beginThread k i t status entered) = pageView k := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split <;> try rfl
  repeat' first | exact retarget_view k i t (~~~t.blockedSignals) | split

open LinuxUserProofs.VM in
private theorem startExit_view (k : KernelData) pid proc status members :
    pageView (startGroupExitMembers k pid proc status members) = pageView k := by
  unfold startGroupExitMembers
  have loop (base : KernelData) (xs : List (Tid × Task)) :
      pageView (xs.foldl (fun k (i,t) => Syscalls.Exit.beginThread k i t (proc.groupExit.getD status) false) base) =
        pageView base := by
    induction xs generalizing base with
    | nil => rfl
    | cons a rest ih =>
      rw [List.foldl_cons, ih]
      exact beginThread_view .. 
  exact loop _ members

open LinuxUserProofs.VM Syscalls in
private theorem fatalStaged (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (group : k.process? pid = some proc)
    (init : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (staged : ¬ ((k.threadsInOrder pid).length == (startGroupExitMembers k pid proc status (k.threadsInOrder pid)).tasks.size &&
      (k.threadsInOrder pid).all (fun (_, t) => t.robustHead == 0 && t.clearChildTid == 0 &&
        !(t.phase matches .starting ..))) = true) :
    runOutcome k [] (Exit.fatal pid status) =
      .ok ⟨.exits,startGroupExitMembers k pid proc status (k.threadsInOrder pid),[]⟩ := by
  apply runOutcome_of_run (growths := none) (cpu' := {})
  simp only [Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = b
  rw [init] at hb
  subst hb
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [group]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rename_i immediate
    exact (staged immediate).elim
  · rfl

local macro "fatalStep" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

local macro "killStep" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

local macro "finishSignals" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))

local macro "exitRetain" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))

-- The new pin's `releaseOpenFile` inlines the old private `releaseFileResources`; its body is
-- the proofs package's `releasedFileResources` (`LinuxLemmas.Close.releaseOpenFile_eq`).
local macro "exitResources" : term => `(LinuxUserProofs.VM.releasedFileResources)

local macro "openexitResources" : tactic => `(tactic| unfold LinuxUserProofs.VM.releasedFileResources)

private theorem replaceOrigin {k v tid} (base : TaskSpaceOrigins k v) {old new : Task}
    (atOld : k.task? tid = some old) (space : old.space = new.space) :
    TaskSpaceOrigins k (v.setTask tid new) := by
  intro i t found
  by_cases h : i = tid
  · subst i
    change (v.tasks.insert tid new)[tid]? = some t at found
    simp at found
    subst t
    exact ⟨old, atOld, space⟩
  · change (v.tasks.insert tid new)[i]? = some t at found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i cmp
      exact (h (by symm; simpa using cmp)).elim
    · exact base _ _ found

private theorem copyPageTasks {s u : KernelData} {slot page} (got : s.copyFilePage slot page = some u) :
    u.tasks = s.tasks := by
  unfold KernelData.copyFilePage at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
  obtain ⟨_, _, _, _, rfl⟩ := got
  rfl

theorem copyFilePages_tasks (s : KernelData) (slot : AddressSpaceId) (addr len : Nat) :
    (s.copyFilePages slot addr len).tasks = s.tasks := by
  have loop (n page : Nat) (k : KernelData) :
      (KernelData.copyFilePages.go slot k page n).tasks = k.tasks := by
    induction n generalizing k page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : k.copyFilePage slot page with
      | none => exact ih _ _
      | some changed => exact (ih (page+1) changed).trans (copyPageTasks got)
  unfold KernelData.copyFilePages
  split
  · rfl
  · apply loop

theorem copyToUser_tasks {s u : KernelData} {addr bytes}
    (done : s.copyToUser addr bytes = some u) : u.tasks = s.tasks := by
  unfold KernelData.copyToUser at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at done
  obtain ⟨task, _, _, _, _, _, rfl⟩ := done
  exact copyFilePages_tasks s task.space addr bytes.length


open Signal.Frame

private theorem forInOrigin {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (keep : ∀ a b, P b → match f a b with | .yield v | .done v => P v)
    (xs : List α) (b : β) (old : P b) : P (forIn xs b f : Id β) := by
  induction xs generalizing b with
  | nil => exact old
  | cons a rest ih =>
    have next := keep a b old
    simp only [List.forIn_cons]
    cases e : f a b with
    | done v => change P v; simpa only [e] using next
    | yield v => apply ih; simpa only [e] using next

private theorem retargetOrigin {initial k} (old : TaskSpaceOrigins initial k) (tid task mask) :
    TaskSpaceOrigins initial (KernelData.retargetSignals k tid task mask) := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · exact old
  · apply forInOrigin (fun (v : BitVec 64 × KernelData) => TaskSpaceOrigins initial v.2) _ _ _ _ old
    intro a b h
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; exact h
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        exact origins_modify h _ (fun t => {t with sharedSignalWake := true}) (fun _ => rfl)
      · simp only [ite_eq_right wake]; exact h


/-- The shared generated external-write description yields memory locality when allocation is monotone. -/
theorem GeneratedMemoryFrame.of_backing_or_trap {k u : KernelData} (frame : ∃ b : BackingStore,
      let next := {k with backing := b}
      u = next ∨ ∃ (tid : Tid) (t : Task) (trap : Trap),
        next.current = some tid ∧ next.task? tid = some t ∧ t.phase = .user ∧
        u = next.setTask tid {t with phase := .trapped trap})
    (cursor : k.backing.nextPage ≤ u.backing.nextPage) : GeneratedMemoryFrame k u := by
  obtain ⟨b,change⟩ := frame
  rcases change with rfl | ⟨tid,t,trap,_,h,_,rfl⟩
  · exact ⟨rfl, fun _ t f => ⟨t,f,rfl⟩,cursor⟩
  · refine ⟨rfl,?_,cursor⟩
    intro i task f
    change (k.tasks.insert tid {t with phase := .trapped trap})[i]? = some task at f
    rw [Std.TreeMap.getElem?_insert] at f
    split at f
    · rename_i cmp
      have same : tid = i := by simpa using cmp
      subst i; cases Option.some.inj f
      exact ⟨t,h,rfl⟩
    · exact ⟨task,f,rfl⟩

theorem generatedPassFrame_of_platform (shared : Files.GeneratedPlatformFrame) (inputs : StepInputs) :
    GeneratedPassFrame P inputs (fun _ _ => {}) := by
  intro s u bits ran
  have frame := shared {s with oracle := .ofList bits} u inputs.tsc inputs.pageFaultPresent ran
  exact GeneratedMemoryFrame.of_backing_or_trap frame.changes frame.cursor

/-- The parent mapping used by the history induction. Its virtual address may change. -/
def ParentPageAt (select : Nat → AddressSpace.Mapping → Prop) (k : KernelData) (addr pb : Nat) : Prop :=
  ∃ sp m, k.space? ⟨0⟩ = some sp ∧ sp.mappingAt? addr = some m ∧ m.backing = some pb ∧ select addr m

/-- For a newly protected parent backing, all peer PTEs predate the allocation. -/
def PeerPagesBelow (k : KernelData) (cutoff : Nat) : Prop :=
  ∀ tid t, tid ≠ pid1 → k.task? tid = some t → t.space ≠ ⟨0⟩ ∧
    ∀ sp, k.space? t.space = some sp → ∀ q p : Nat, (sp.pages[q]?).bind (·.backing) = some p → p < cutoff

theorem PeerPagesBelow.omits {k cutoff pb} (bounded : PeerPagesBelow k cutoff) (fresh : cutoff ≤ pb) :
    PeerPagesOmit k pb := by
  constructor
  intro tid t other found
  obtain ⟨nz,bound⟩ := bounded tid t other found
  exact ⟨nz,fun sp seen q hit => (Nat.not_lt_of_ge fresh) (bound sp seen q pb hit)⟩

open LinuxUserProofs.VM

private theorem beginThreadOrigin {k base} (orig : TaskSpaceOrigins base k) (i t status entered) :
    TaskSpaceOrigins base (Exit.beginThread k i t status entered) := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · exact orig
  · let store := match t.phase with | .starting _ addr => some addr | _ => none
    let w : Task.ExitWork := ⟨status,.cleanup,store,t.heldWait,entered⟩
    let v := (k.retargetSignals i t (~~~t.blockedSignals)).modifyTask i fun task =>
      Rseq.clear {task with phase := .exiting w, pendingSignals := []}
    have keep : TaskSpaceOrigins base v := origins_modify (retargetOrigin orig i t (~~~t.blockedSignals)) i
      (fun task => Rseq.clear {task with phase := .exiting w, pendingSignals := []}) (fun _ => rfl)
    change TaskSpaceOrigins base (if !v.onlyLiveThread i t.process then v else v.modifyProcess t.process
      fun group => {group with groupExit := group.groupExit <|> some status})
    split <;> exact keep

private theorem startExitOrigin {k base} (orig : TaskSpaceOrigins base k) (pid proc status members) :
    TaskSpaceOrigins base (startGroupExitMembers k pid proc status members) := by
  unfold startGroupExitMembers
  have loop (v : KernelData) (xs : List (Tid × Task)) (old : TaskSpaceOrigins base v) :
      TaskSpaceOrigins base (xs.foldl (fun k (i,t) => Exit.beginThread k i t (proc.groupExit.getD status) false) v) := by
    induction xs generalizing v with
    | nil => exact old
    | cons a rest ih =>
      rw [List.foldl_cons]
      obtain ⟨i,t⟩ := a
      exact ih _ (beginThreadOrigin old i t (proc.groupExit.getD status) false)
  exact loop _ members orig

/-- Staging group death preserves every surviving task's space, the raw space table,
and the allocation cursor, including when the engine first clears the unkillable flag. -/
theorem fatalStagingMemory {s u : KernelState} (pid : ProcessId) (status : ExitStatus)
    (events : List Event) (forced : Bool) {k proc log}
    (atStart : (if forced then s.external.clearUnkillable pid else s.external) = k)
    (group : k.process? pid = some proc)
    (ordinary : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (staged : ¬ ((k.threadsInOrder pid).length == (startGroupExitMembers k pid proc status (k.threadsInOrder pid)).tasks.size &&
      (k.threadsInOrder pid).all (fun (_, t) => t.robustHead == 0 && t.clearChildTid == 0 &&
        !(t.phase matches .starting ..))) = true)
    (done : killStep s pid status events forced = .next u log) :
    GeneratedMemoryFrame s.external u.external := by
  have before : k.tasks = s.external.tasks ∧ k.spaces = s.external.spaces ∧ k.backing.nextPage = s.external.backing.nextPage := by
    rw [← atStart]
    split <;> first | exact ⟨rfl,rfl,rfl⟩ | (unfold KernelData.clearUnkillable; split <;> exact ⟨rfl,rfl,rfl⟩)
  have ran := fatalStaged k pid proc status group ordinary staged
  conv at done => lhs; whnf
  change (match runOutcome (if forced then s.external.clearUnkillable pid else s.external) [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (events ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop) = _ at done
  rw [atStart,ran] at done
  cases done
  have v := startExit_view k pid proc status (k.threadsInOrder pid)
  refine ⟨(congrArg Prod.fst v).trans before.2.1, startExitOrigin ?_ _ _ _ _, ?_⟩
  · intro tid t h
    exact ⟨t,by simpa only [KernelData.task?,before.1] using h,rfl⟩
  · exact Nat.le_of_eq ((congrArg Prod.snd v).trans before.2.2).symm

private theorem reapMemoryFrame (k : KernelData) (pid : ProcessId) :
    GeneratedMemoryFrame k (k.reapProcess pid) := by
  refine ⟨rfl,?_,Nat.le_refl _⟩
  intro tid t found
  change (k.reapProcess pid).tasks[tid]? = some t at found
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at found
  obtain ⟨old,was,update⟩ := Option.map_eq_some_iff.mp found
  cases update
  exact ⟨old,was,by split <;> first | rfl | split <;> rfl⟩

private theorem prepareFrame {k u : KernelData} {pid queue}
    (ok : k.prepareParentNotification pid = .ok (u,queue)) : GeneratedMemoryFrame k u := by
  cases childEq : k.process? pid with
  | none => simp [KernelData.prepareParentNotification, childEq] at ok
  | some child =>
    cases ownerEq : child.parentThread with
    | none =>
      cases auto : child.externalParent.isNone && k.tasks.isEmpty <;>
        simp [KernelData.prepareParentNotification, childEq, ownerEq, auto, Pure.pure, Except.pure] at ok <;>
        obtain ⟨rfl, rfl⟩ := ok <;> first | exact ⟨rfl,fun _ t h => ⟨t,h,rfl⟩,Nat.le_refl _⟩ | exact reapMemoryFrame _ _
    | some owner =>
      cases taskEq : k.task? owner with
      | none => simp [KernelData.prepareParentNotification, childEq, ownerEq, taskEq] at ok
      | some task =>
        cases parentEq : k.process? task.process with
        | none => simp [KernelData.prepareParentNotification, childEq, ownerEq, taskEq, parentEq] at ok
        | some parent =>
          let action := parent.action Signal.SIGCHLD
          cases already : (action.handler == Signal.SIG_IGN || parent.groupExit.isSome ||
            parent.sharedPending.any (·.number == Signal.SIGCHLD)) <;>
            cases need : (!action.ignores Signal.SIGCHLD || Signal.member task.blockedSignals Signal.SIGCHLD) <;>
            cases reap : (action.handler == Signal.SIG_IGN || action.flags &&& Signal.SA_NOCLDWAIT != 0) <;>
            simp only [action] at already need reap <;>
            simp only [KernelData.prepareParentNotification, childEq, ownerEq, taskEq, parentEq,
              already, need, reap, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at ok <;>
            obtain ⟨rfl, rfl⟩ := ok <;> first | exact ⟨rfl,fun _ t h => ⟨t,h,rfl⟩,Nat.le_refl _⟩ | exact reapMemoryFrame _ _

theorem finishProcessFrame {k u : KernelData} {pid status notify events}
    (ok : k.finishProcess pid status notify = .ok (u,events)) : GeneratedMemoryFrame k u := by
  let v := k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some notify}
  change (do let (next,flag) ← v.prepareParentNotification pid
             if flag then pure ({next with notifyingChild := some pid}, [])
             else pure (next, [Event.exit pid status])) = _ at ok
  cases ran : v.prepareParentNotification pid with
  | error e => rw [ran] at ok; contradiction
  | ok pair =>
    obtain ⟨next,flag⟩ := pair
    have keep := prepareFrame ran
    rw [ran] at ok
    cases flag <;> cases ok <;> exact ⟨keep.spaces,keep.taskSpace,keep.cursor⟩
private theorem fatalPreconditions {k : KernelData} {pid status r}
    (ok : runOutcome k [] (Exit.fatal pid status) = .ok r) :
    pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () ∧ ∃ proc, k.process? pid = some proc := by
  let c : Context := {kernel := k, answers := [], cpu := {}}
  unfold runOutcome at ok
  cases h : (Exit.fatal pid status).run c with
  | error e =>
    change (do let (out,ctx) ← (Exit.fatal pid status).run c
               if !ctx.answers.isEmpty then throw (Stop.input .extra)
               pure (⟨out,ctx.kernel,ctx.events⟩ : Result)) = _ at ok
    rw [h] at ok; contradiction
  | ok pair =>
    simp only [Exit.fatal,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.run,
      Except.bind,Except.pure] at h
    conv at h => lhs; arg 2; whnf
    generalize check : ProcessId.requireNotGlobalInit _ _ = b at h
    change pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = b at check
    cases b with
    | error e => contradiction
    | ok value =>
      cases value
      refine ⟨rfl,?_⟩
      conv at h => lhs; arg 2; whnf
      dsimp only at h
      conv at h => lhs; arg 2; whnf
      cases group : k.process? pid with
      | none =>
        change c.kernel.process? pid = none at group
        simp only [group] at h
        contradiction
      | some proc => exact ⟨proc,rfl⟩

/-- Exact fast-path test in the pinned fatal-exit handler, after group-exit
commit and before any member is advanced through cleanup, release and notify. -/
def ImmediateFatal (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus) : Prop :=
  let members := k.threadsInOrder pid
  (members.length == (startGroupExitMembers k pid proc status members).tasks.size &&
    members.all (fun (_, t) => t.robustHead == 0 && t.clearChildTid == 0 &&
      !(t.phase matches .starting ..))) = true

private theorem fatalCases {s u : KernelState} {pid status events forced es}
    (done : killStep s pid status events forced = .next u es) :
    GeneratedMemoryFrame s.external u.external ∨
    ∃ k proc, (if forced then s.external.clearUnkillable pid else s.external) = k ∧
      k.process? pid = some proc ∧ ImmediateFatal k pid proc status := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have result := done
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (events ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop) = _ at result
  cases ran : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [ran] at result; cases stop <;> contradiction
  | ok r =>
    obtain ⟨ordinary,proc,group⟩ := fatalPreconditions ran
    by_cases terminal : ImmediateFatal k pid proc status
    · exact .inr ⟨k,proc,rfl,group,terminal⟩
    · exact .inl (fatalStagingMemory pid status events forced rfl group ordinary terminal done)

/-- Run from kernel `k`, a body ends at `k` or at `k` with the caller's credentials replaced. -/
private def CredentialsEnd {α : Type} (k : KernelData) (tid : Tid) (task : Task) (m : SysM α) : Prop :=
  ∀ c v u, c.kernel = k → m.run c = .ok (v,u) →
    u.kernel = k ∨ ∃ creds, u.kernel = k.setTask tid {task with credentials := creds}

private theorem credentialsEnd_pure {α : Type} {k tid task} (x : α) : CredentialsEnd k tid task (pure x) := by
  intro c v u same ran
  cases ran
  exact .inl same

private theorem credentialsEnd_throw {α : Type} {k tid task} (e : Stop) :
    CredentialsEnd k tid task (throw e : SysM α) := by
  intro c v u same ran
  contradiction

private theorem credentialsEnd_ite {α : Type} {k tid task} (cond : Prop) [Decidable cond] {a b : SysM α}
    (yes : CredentialsEnd k tid task a) (no : CredentialsEnd k tid task b) :
    CredentialsEnd k tid task (if cond then a else b) := by
  split <;> assumption

private theorem credentialsEnd_bind {α β : Type} {k tid task} {m : SysM α} {f : α → SysM β}
    (first : ∀ P, Keeps P m) (later : ∀ x, CredentialsEnd k tid task (f x)) :
    CredentialsEnd k tid task (m >>= f) := by
  intro c v u same ran
  obtain ⟨x, mid, run, rest⟩ := bindSuccess ran
  exact later x mid v u ((first (· = k)) c x mid same run) rest

private theorem credentialsEnd_modify {β : Type} {k tid task} {f : Task → Task} {g : Unit → SysM β}
    (selected : k.current = some tid) (caller : k.currentTask? = some task)
    (shape : ∃ creds, f task = {task with credentials := creds}) (later : ∀ x P, Keeps P (g x)) :
    CredentialsEnd k tid task (modifyCurrentTask f >>= g) := by
  intro c v u same ran
  obtain ⟨x, mid, run, rest⟩ := bindSuccess ran
  have kept := later x (· = mid.kernel) mid v u rfl rest
  obtain ⟨creds, eq⟩ := shape
  have written : mid.kernel = k.setTask tid (f task) := by
    subst same
    unfold modifyCurrentTask at run
    obtain ⟨tid', c1, r1, run⟩ := bindSuccess run
    obtain ⟨t, c2, r2, run⟩ := bindSuccess run
    unfold getCurrent at r1
    simp only [StateT.run_bind, StateT.run_get, pure_bind, selected] at r1
    cases r1
    unfold getCurrentTask at r2
    simp only [StateT.run_bind, StateT.run_get, pure_bind, caller] at r2
    cases r2
    unfold modifyKernel setKernel at run
    cases run
    rfl
  exact .inr ⟨creds, by rw [kept, written, eq]⟩

set_option maxHeartbeats 1200000 in
private theorem setresidKernel {c last : Context} {tid task kind args v}
    (selected : c.kernel.current = some tid) (caller : c.kernel.currentTask? = some task)
    (ok : (Setresid.execute kind args).run c = .ok (v,last)) :
    last.kernel = c.kernel ∨ ∃ creds, last.kernel = c.kernel.setTask tid {task with credentials := creds} := by
  have «ends» : CredentialsEnd c.kernel tid task (Setresid.execute kind args) := by
    unfold Setresid.execute
    repeat' first
      | apply credentialsEnd_pure
      | apply credentialsEnd_throw
      | (apply credentialsEnd_modify selected caller <;> first | exact ⟨_, rfl⟩ | (intro _ _; apply keeps_pure))
      | refine credentialsEnd_bind (fun P => ?_) (fun _ => ?_)
      | apply credentialsEnd_ite
      | apply keeps_if
      | apply keeps_pure
      | apply keeps_throw
      | apply keeps_get
      | apply keeps_readAnswer
      | refine keeps_bind ?_ (fun _ => ?_)
      | split
      | dsimp only
      | unfold getCurrentTask
      | unfold getProcess
      | unfold getCurrent
      | unfold peekError?
      | unfold peekAnswer?
      | unfold readErrorAnswer?
      | unfold Recorded.require
      | unfold liftRequire
  exact «ends» c v last rfl ok

private theorem retarget_size (k : KernelData) (i : Tid) (task : Task) (mask : BitVec 64) :
    (k.retargetSignals i task mask).tasks.size = k.tasks.size := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply forIn_preserves (fun (b : BitVec 64 × KernelData) => b.2.tasks.size)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        exact Std.TreeMap.size_modify
      · simp only [ite_eq_right wake]; rfl


private theorem beginThread_size (k : KernelData) i t status entered :
    (Syscalls.Exit.beginThread k i t status entered).tasks.size = k.tasks.size := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · repeat' first | exact Std.TreeMap.size_modify.trans (retarget_size k i t _) | split

/-- Immediate teardown runs only when the dying group occupies the entire task table. -/
theorem not_immediateFatal_of_peer_count {k : KernelData} {pid : ProcessId} {proc : Process} {status : ExitStatus}
    (fewer : (k.threadsInOrder pid).length < k.tasks.size) : ¬ ImmediateFatal k pid proc status := by
  have size (base : KernelData) (xs : List (Tid × Task)) :
      (xs.foldl (fun k (i,t) => Syscalls.Exit.beginThread k i t (proc.groupExit.getD status) false) base).tasks.size =
        base.tasks.size := by
    induction xs generalizing base with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons, ih]; exact beginThread_size ..
  unfold ImmediateFatal startGroupExitMembers
  simp only [size, Bool.and_eq_true, beq_iff_eq]
  exact fun h => (Nat.ne_of_lt fewer) h.1
/-- A live task in any other process excludes immediate fatal teardown,
regardless of the number of threads in the dying group. -/
theorem not_immediateFatal_of_other_process {k : KernelData} {pid proc status i t}
    (live : k.task? i = some t) (other : t.process ≠ pid) : ¬ ImmediateFatal k pid proc status := by
  apply not_immediateFatal_of_peer_count
  rw [KernelData.threadsInOrder, List.length_mergeSort, ← Std.TreeMap.length_toList]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(i,t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr live, by simpa using other⟩

/-- With a resident task outside the dying process, a successful fatal decision
preserves all space mappings, the task space origins, and the backing cursor bound. -/
theorem fatalFrame_of_other_process {s u : KernelState} {pid status events forced log i t}
    (live : s.external.task? i = some t) (other : t.process ≠ pid)
    (done : killStep s pid status events forced = .next u log) :
    GeneratedMemoryFrame s.external u.external := by
  rcases fatalCases done with frame | ⟨k,proc,atStart,_,fast⟩
  · exact frame
  · have tasks : k.tasks = s.external.tasks := by
      rw [← atStart]
      split <;> first | rfl | (unfold KernelData.clearUnkillable; split <;> rfl)
    have seen : k.task? i = some t := by simpa only [KernelData.task?,tasks] using live
    exact False.elim (not_immediateFatal_of_other_process seen other fast)

/-- In the root PID namespace an accepted fatal decision preserves the space table
and task space origins whenever the init task is still resident. -/
theorem fatalFrame_with_init {s u : KernelState} {pid status events forced log t}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (live : s.external.task? pid1 = some t) (init : t.process = .namespaceInit)
    (done : killStep s pid status events forced = .next u log) :
    GeneratedMemoryFrame s.external u.external := by
  apply fatalFrame_of_other_process live _ done
  rw [init]
  intro eqn
  subst pid
  let k := if forced then s.external.clearUnkillable .namespaceInit else s.external
  have host : k.hostFacts.nestedPidNamespace = .known false := by
    dsimp only [k]
    split <;> exact root
  change (match runOutcome k [] (Exit.fatal .namespaceInit status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (events ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop) = _ at done
  cases h : runOutcome k [] (Exit.fatal .namespaceInit status) with
  | error stop => rw [h] at done; cases stop <;> contradiction
  | ok r =>
    have guard := (fatalPreconditions h).1
    rw [host] at guard
    contradiction

local macro "retryCopy" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.growingStacksFrom)

local macro "reparentExit" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent)

local macro "expandReparent" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent)
  `(tactic| unfold $id:ident)

open Loader in
/-- Installing a new ELF image preserves peer isolation across the simultaneous
space-table and leader-task updates in execve, before releasing the old resources. -/
theorem PeerPagesOmit.execImageInstall {k u : KernelData} {pb} (old : PeerPagesOmit k pb)
    (low : pb < k.backing.nextPage) (leader : Tid) (task : Task)
    (layout : Layout) (program : Executable) (input : Loader.Input) (choice : Choice) (file : FileId)
    (interpreter : Option Interpreter)
    (assigned : task.space.val = 1 + k.spaces.foldl (fun n id _ => max n id.val) 0)
    (tasks : u.tasks = k.tasks.insert leader task)
    (spaces : u.spaces = k.spaces.insert task.space
      (layout.image program input choice k.backing (some file) interpreter).space) :
    PeerPagesOmit u pb := by
  have nz : task.space ≠ ⟨0⟩ := by intro equal; rw [equal] at assigned; change 0 = 1 + _ at assigned; omega
  have imageSafe := execImage_omitsBacking layout program input choice k.backing (some file) interpreter low
  have excluded (id : AddressSpaceId) (prior : id = task.space ∨ SpaceOmits k id pb) : SpaceOmits u id pb := by
    intro sp found
    change u.spaces[id]? = some sp at found
    rw [spaces,Std.TreeMap.getElem?_insert] at found
    split at found
    · cases Option.some.inj found; exact imageSafe
    · rename_i cmp
      rcases prior with rfl | safe
      · simp at cmp
      · exact safe sp found
  constructor
  intro i t other hit
  change u.tasks[i]? = some t at hit
  rw [tasks,Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit; exact ⟨nz,excluded _ (.inl rfl)⟩
  · obtain ⟨different,safe⟩ := old.peer i t other hit
    exact ⟨different,excluded _ (.inr safe)⟩

private theorem fileTables_trans {k u w : KernelData} (x : MemoryCallTables k u) (y : MemoryCallTables u w) :
    MemoryCallTables k w :=
  ⟨y.1.trans x.1,y.2.1.trans x.2.1,y.2.2.1.trans x.2.2.1,
    y.2.2.2.1.trans x.2.2.2.1,Nat.le_trans x.2.2.2.2 y.2.2.2.2⟩

private theorem fillTables (k : KernelData) (file : FileId) (xs : List Nat) :
    MemoryCallTables k (k.fillHoles file xs) := by
  induction xs generalizing k with
  | nil => exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply fileTables_trans _ (ih _)
    repeat' first | exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩ | exact ⟨rfl,rfl,rfl,rfl,Nat.le_succ _⟩ | split

private theorem syncTables (k : KernelData) (file : FileId) : MemoryCallTables k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩
  · split <;> exact fillTables _ file _

local macro "openModelWait" : tactic => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait)
  `(tactic| unfold $fn:ident)
section
open LinuxUser.Syscalls.Files
theorem read_missing_body {c : Context} {tab sp} {args : Read.Arguments}
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp)
    (missing : tab.descriptors.get? args.descriptor.toNat = none) :
    (Read.execute args).run c = .ok (.returns Errno.EBADF.result,c) := by
  have desc := descriptorContext_run_none c.kernel tab args.descriptor.toNat c missing
  simp only [Read.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,StateT.run_pure,table,space,pure_bind,desc]
  <;> rfl
theorem write_missing_body {c : Context} {tab sp} {args : Write.Arguments}
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp)
    (missing : tab.descriptors.get? args.descriptor.toNat = none) :
    (Write.execute args).run c = .ok (.returns Errno.EBADF.result,c) := by
  have desc := descriptorContext_run_none c.kernel tab args.descriptor.toNat c missing
  simp only [Write.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,StateT.run_pure,table,space,pure_bind,desc]
  <;> rfl
end
theorem waitResumeNoChildren {c : Context} {t : Task} (target : WaitTarget) (address usage)
    (caller : c.kernel.currentTask? = some t)
    (empty : ((match target with
      | .any => c.kernel.processes.toList
      | .pid wanted => ((c.kernel.process? wanted.toProcessId).map fun p => (wanted.toProcessId,p)).toList
      | .stalePid => []).filter (fun (p : ProcessId × Process) => c.kernel.parentProcess? p.2 == some t.process)) = []) :
    (Wait4.resume target address usage).run c = .ok (.returns Errno.ECHILD.result,c) := by
  unfold Wait4.resume
  openModelWait
  simp only [getCurrentTask, StateT.run_bind, StateT.run_get, StateT.run_pure, caller, pure_bind]
  cases target <;> simp_all only <;> first | rfl | (rw [empty]; rfl)
local macro "exitCheckInit" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))
local macro "exitReparent" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))

section
open LinuxUser.Syscalls.Files
local macro "basicSeek" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))
local macro "openBasicSeek" : tactic => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic)
  `(tactic| unfold $fn:ident at *)
end
/-- Every socket is a VSOCK socket (`Socket.ProtocolState` has only `.vsock`). -/
def InetOrVsock (k : KernelData) : Prop := ∀ sid sock, k.socket? sid = some sock →
  ∃ state, sock.protocolState = .vsock state

theorem releaseOpenFile_family {k u : KernelData} {id es} (clean : NoKvm k)
    (families : InetOrVsock k) (done : k.releaseOpenFileCheckedE id = .ok (u,es)) :
    u.spaces = k.spaces ∧ u.tasks = k.tasks ∧ u.backing = k.backing ∧ NoKvm u ∧ InetOrVsock u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok done
  have kept := releasedFileResources_kept clean id
  have midFamily : InetOrVsock (releasedFileResources k id) := by
    intro sid sock found
    exact families sid sock (by simpa only [KernelData.socket?, kept.sockets] using found)
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact ⟨rfl,rfl,rfl,clean,families⟩
  split
  · refine ⟨kept.spaces, kept.tasks, kept.backing, ⟨kept.noKvm.files, kept.noKvm.vms⟩, ?_⟩
    intro other sock found
    change ((releasedFileResources k id).sockets.sockets.erase _)[other]? = some sock at found
    rw [Std.TreeMap.getElem?_erase] at found
    split at found
    · contradiction
    · exact midFamily other sock found
  all_goals exact ⟨kept.spaces,kept.tasks,kept.backing,kept.noKvm,midFamily⟩

theorem PeerPagesBelow.of_peer_tables {before after : KernelData} {bound : Nat}
    (old : PeerPagesBelow before bound) (tasks : after.tasks = before.tasks)
    (unchanged : ∀ id : AddressSpaceId, id ≠ ⟨0⟩ → after.space? id = before.space? id) :
    PeerPagesBelow after bound := by
  intro i t ne seen
  obtain ⟨nz,lower⟩ := old i t ne (by simpa only [KernelData.task?,tasks] using seen)
  exact ⟨nz,fun sp found => lower sp ((unchanged t.space nz).symm.trans found)⟩

theorem PeerPagesBelow.parentStackGrowth {k : KernelData} {bound : Nat} (old : PeerPagesBelow k bound)
    (start count perm kind) : PeerPagesBelow (StackGrowth.grow k ⟨0⟩ start count perm kind) bound := by
  unfold StackGrowth.grow
  split
  · exact old
  · refine PeerPagesBelow.of_peer_tables old ?_ ?_
    · rfl
    intro id ne
    simp [KernelData.modifySpace,KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,KernelData.space?,
      Std.TreeMap.getElem?_modify,Ne.symm ne]

theorem parentSpace_childRepair {k u : KernelData} {tid trap task}
    (found : k.task? tid = some task) (peer : task.space ≠ ⟨0⟩)
    (repair : Attempt.repairWrite? k tid trap = some u) : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
  obtain ⟨_,_,t,live,_,_,_,_,after,copy,rfl⟩ := repair
  cases Option.some.inj (live.symm.trans found)
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,_,⟨mapping,store⟩,_,rfl⟩ := copy
  simp [KernelData.space?,KernelData.modifyTask,KernelData.modifySpace,Std.TreeMap.getElem?_modify,peer]

theorem parentSpace_childStackGrowth {k u : KernelData} {tid trap fails task}
    (found : k.task? tid = some task) (peer : task.space ≠ ⟨0⟩)
    (growth : Attempt.growStack? k tid trap fails = some u) : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at growth
  obtain ⟨_,_,t,live,outcome⟩ := growth
  cases Option.some.inj (live.symm.trans found)
  split at outcome <;> try contradiction
  cases outcome
  unfold StackGrowth.grow
  split
  · rfl
  · simp [KernelData.space?,KernelData.modifyTask,KernelData.modifySpace,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,Std.TreeMap.getElem?_modify,peer]
theorem parentSpace_childAttempt {s : KernelState} {tid}
    (p : Machine.Platform) (task : KernelData.UserExecution s.external tid)
    (different : task.task.space ≠ ⟨0⟩) (inputs : StepInputs) (acc : Attempt.Accelerators)
    (pass : GeneratedPassFrame p inputs acc) :
    AttemptPost (fun k => k.space? ⟨0⟩ = s.external.space? ⟨0⟩ ∧ TaskSpaceOrigins s.external k)
      (Attempt.run p s task inputs acc) := by
  have nz {k : KernelData} {t : Task} (orig : TaskSpaceOrigins s.external k) (live : k.task? tid = some t) :
      t.space ≠ ⟨0⟩ := by
    obtain ⟨old,found,same⟩ := orig tid t live
    have src : s.external.task? tid = some task.task := Option.get_mem task.present
    cases Option.some.inj (found.symm.trans src)
    exact fun eq => different (same.trans eq)
  unfold Attempt.run
  split
  · trivial
  apply attemptPost_restart
  · intro a b bits pre step
    have frame := pass a b bits step
    refine ⟨(by simpa only [KernelData.space?,frame.spaces] using pre.1),?_⟩
    intro i t seen
    obtain ⟨mid,known,space⟩ := frame.taskSpace i t seen
    obtain ⟨before,old,equal⟩ := pre.2 i mid known
    exact ⟨before,old,equal.trans space⟩
  · intro k trap u pre repair
    have found : (k.task? tid).isSome = true := by
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at repair
      obtain ⟨_,_,t,seen,_⟩ := repair
      exact Option.isSome_of_eq_some seen
    have seen := Option.get_mem found
    exact ⟨(parentSpace_childRepair seen (nz pre.2 seen) repair).trans pre.1,origins_copy pre.2 repair⟩
  · intro k trap fails u pre growth
    have found : (k.task? tid).isSome = true := by
      unfold Attempt.growStack? at growth
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at growth
      obtain ⟨_,_,t,seen,_⟩ := growth
      exact Option.isSome_of_eq_some seen
    have seen := Option.get_mem found
    exact ⟨(parentSpace_childStackGrowth seen (nz pre.2 seen) growth).trans pre.1,origins_grow pre.2 growth⟩
  · exact ⟨rfl,fun _ t seen => ⟨t,seen,rfl⟩⟩
theorem ParentPageAt.of_parent_space {k u : KernelData} {select addr pb} (page : ParentPageAt select u addr pb)
    (same : k.space? ⟨0⟩ = u.space? ⟨0⟩) : ParentPageAt select k addr pb := by
  obtain ⟨sp,m,vm,mapped,back,property⟩ := page
  exact ⟨sp,m,same.trans vm,mapped,back,property⟩

theorem parentSpace_childRun {s u : KernelState} {tid es}
    (p : Machine.Platform) (task : KernelData.UserExecution s.external tid) (different : task.task.space ≠ ⟨0⟩)
    (inputs : StepInputs) (acc : Attempt.Accelerators) (pass : GeneratedPassFrame p inputs acc)
    (active : s.external.userExecution? tid = some task)
    (onTrap : ∀ (v : KernelState) trap (ref : KernelData.TaskAt v.external tid),
      Attempt.run p s task inputs acc = .trap trap v →
      Engine.trapped p v ref trap inputs.failingFrameGrowths = .next u es →
      u.external.space? ⟨0⟩ = v.external.space? ⟨0⟩)
    (step : Engine.step p s (.run inputs) acc = .next u es) : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  have post := parentSpace_childAttempt p task different inputs acc pass
  simp only [Engine.step,task.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,active] at step
  cases ran : Attempt.run p s task inputs acc with
  | reject | gap => simp [ran] at step
  | completed v => simp only [ran] at step post; cases step; exact post.1
  | syscall v =>
    simp only [ran] at step post
    split at step <;> first | contradiction | (cases step; exact post.1)
  | trap tr v =>
    simp only [ran] at step post
    split at step <;> first | contradiction | exact (onTrap v tr _ ran step).trans post.1
local macro "growthOldRegion" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUserProofs.VM.StackGrowth `LinuxUserProofs.VM.mapPages_region_right)
  `(@$fn:ident)
open LinuxUserProofs in
theorem parentStackGrowth_private_origin {k : KernelData} {sp : AddressSpace}
    {start count addr pb select} {r : AddressSpace.Region}
    (vm : k.space? ⟨0⟩ = some sp) (owned : VM.Owns sp (start+count) r)
    (anon : r.kind = .privateAnonymous) (down : r.growsDown = true)
    (wipe : r.wipeOnFork = false) (locked : r.locked = false)
    (bound : PeerPagesBelow k k.backing.nextPage)
    (after : ParentPageAt select (StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous) addr pb) :
    ParentPageAt select k addr pb ∨
    (k.backing.nextPage ≤ pb ∧ PeerPagesBelow (StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous) k.backing.nextPage) := by
  by_cases zero : count = 0
  · exact Or.inl (by simpa [StackGrowth.grow,zero] using after)
  obtain ⟨grown,m,table,mapped,back,prop⟩ := after
  let p := addr / BackingStore.pageSize
  by_cases inside : start ≤ p ∧ p < start+count
  · obtain ⟨v,n,tab,hit,allocation,_⟩ := VM.stackGrowth_newMapping k ⟨0⟩ sp vm start count p r.permissions .privateAnonymous inside.1 inside.2
    have eq := Option.some.inj (tab.symm.trans table)
    subst v
    change grown.mapping? p = some m at mapped
    have equal := Option.some.inj (hit.symm.trans mapped)
    subst n
    have value := Option.some.inj (back.symm.trans allocation)
    exact Or.inr ⟨by rw [value]; exact Nat.le_add_right _ _,bound.parentStackGrowth _ _ _ _⟩
  · let base := sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true
    let added : AddressSpace.Region := {pageCount := count, permissions := r.permissions, growsDown := true}
    have newOwn : VM.Owns base start added := VM.owns_mapRegion_new sp start added _ (Nat.pos_of_ne_zero zero)
    have old := growthOldRegion sp start k.backing.nextPage count r.permissions .privateAnonymous true zero r owned (start+count) r owned.1 (Nat.le_refl _)
    have present : k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp := vm
    simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
      Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,present,Option.map_some] at table
    rw [newOwn.1,old] at table
    simp [added,AddressSpace.Region.mayMerge,anon,down,locked,wipe,AddressSpace.BackingKind.advance] at table
    subst grown
    have same := VM.mergedStack_mapping_outside sp start k.backing.nextPage count r owned.1 anon down (Nat.pos_of_ne_zero zero) p (by omega)
    exact Or.inl ⟨sp,m,vm,same.symm.trans mapped,back,prop⟩
private def duplicateBound (v : AddressSpace × BackingStore) : Prop :=
  ∀ q p : Nat, (v.1.pages[q]?).bind (·.backing) = some p → p < v.2.nextPage
private theorem duplicateBound_step (sp : AddressSpace) (acc : AddressSpace × BackingStore) (x : Nat × AddressSpace.Page)
    (low : duplicateBound acc) : duplicateBound (duplicateEntry sp acc x) := by
  rcases acc with ⟨child,store⟩
  rcases x with ⟨j,d⟩
  simp only [duplicateEntry,Id.run,pure]
  split <;> try exact low
  split <;> try exact low
  split <;> try exact low
  split <;> intro q p hit <;> change p < store.nextPage + 1
  all_goals
    change ((child.pages.insert j {d with backing := some store.nextPage})[q]?).bind (·.backing) = some p at hit
    rw [Std.TreeMap.getElem?_insert] at hit
    split at hit
    · change some store.nextPage = some p at hit
      exact (Option.some.inj hit) ▸ Nat.lt_succ_self store.nextPage
    · exact Nat.lt_succ_of_lt (low q p hit)
theorem duplicate_pages_below_cursor (sp : AddressSpace) (store : BackingStore)
    (old : ∀ q p : Nat, (sp.pages[q]?).bind (·.backing) = some p → p < store.nextPage) :
    ∀ q p : Nat, ((sp.duplicate store).1.pages[q]?).bind (·.backing) = some p → p < (sp.duplicate store).2.nextPage := by
  have fold (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore)
      (low : duplicateBound acc) : duplicateBound (xs.foldl (duplicateEntry sp) acc) := by
    induction xs generalizing acc with
    | nil => exact low
    | cons x xs ih => exact ih _ (duplicateBound_step _ _ _ low)
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact fold sp.pages.toList _ old
open LinuxUser.Loader LinuxUserProofs.VM in
theorem loadedStackRegion {program : Executable} {input : Loader.Input} {launch : Launch} {choice : Choice}
    {tid : Tid} {s : KernelState} (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none) :
    ∃ sp, s.external.space? ⟨0⟩ = some sp ∧ Owns sp ((layout program input launch choice).bottom / pageSize)
      (stackRegion program input launch choice) := by
  obtain ⟨hfail, rfl⟩ := load_ok hload static
  refine ⟨_, build_space _ program input launch choice tid, ?_⟩
  let a := (layout program input launch choice).stackPointer
  have hlo : (layout program input launch choice).bottom ≤ a := (layout_bottom_le program input launch choice).2.1
  have hhi : a < (layout program input launch choice).top := layout_stackPointer_lt program input launch choice hpossible
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hle := (layout_bottom_le program input launch choice).2.2
  have hheld0 := pageHeld_stackImage program input launch choice (P := a / BackingStore.pageSize)
  generalize hf : (layout program input launch choice).bottom / pageSize = f at hheld0
  have hP : f ≤ a / BackingStore.pageSize ∧
      a / BackingStore.pageSize < f + (stackRegion program input launch choice).pageCount := by
    have hcount : (stackRegion program input launch choice).pageCount =
        ((layout program input launch choice).top - (layout program input launch choice).bottom) /
          pageSize := rfl
    rw [← hf, hcount]
    simp only [Loader.pageSize, BackingStore.pageSize] at hb ht ⊢
    omega
  have hheld := hheld0 hP.1 hP.2
  have hfinal : PageHeld (program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) (stackImage program input launch choice)) f
      (stackRegion program input launch choice) (a / BackingStore.pageSize) := by
    refine PageHeld.foldl _ program.loads _ (fun img segment hmem hp => ?_) hheld
    obtain ⟨hsize, hapart⟩ := segments_of_failure hfail segment hmem
    simp only [LoadSegment.pages] at hapart
    refine hp.mapSegment_apart (segment := segment.shift (bias program choice)) hsize ?_
    have hbss : (segment.shift (bias program choice)).bssEnd =
        pageAlign ((segment.shift (bias program choice)).vaddr +
          (segment.shift (bias program choice)).memsz) := rfl
    rw [hbss]
    have hcount : (stackRegion program input launch choice).pageCount =
        ((layout program input launch choice).top - (layout program input launch choice).bottom) /
          pageSize := rfl
    simp only [Loader.pageSize, BackingStore.pageSize] at hb ht hcount
    have hfp : f * BackingStore.pageSize = (layout program input launch choice).bottom := by
      rw [← hf]
      simp only [Loader.pageSize, BackingStore.pageSize]
      omega
    have htp : (f + (stackRegion program input launch choice).pageCount) *
        BackingStore.pageSize = (layout program input launch choice).top := by
      rw [← hf, hcount]
      simp only [Loader.pageSize, BackingStore.pageSize]
      omega
    rw [hfp, htp]
    omega
  obtain ⟨hown, hlo', hhi', data, bp, hpage, hbp, hlt⟩ := hfinal
  exact hown
open LinuxUserProofs.VM in
theorem grow_private_stack_region {k : KernelData} {sp : AddressSpace} {start count : Nat} {r : AddressSpace.Region}
    (vm : k.space? ⟨0⟩ = some sp) (own : Owns sp (start+count) r)
    (anon : r.kind = .privateAnonymous) (down : r.growsDown = true)
    (wipe : r.wipeOnFork = false) (locked : r.locked = false) :
    ∃ grown, (StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous).space? ⟨0⟩ = some grown ∧
      Owns grown start {r with pageCount := count + r.pageCount} := by
  by_cases z : count = 0
  · subst count
    exact ⟨sp,by simpa [StackGrowth.grow] using vm,by simpa using own⟩
  let base := sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true
  let a : AddressSpace.Region := {pageCount := count, permissions := r.permissions, growsDown := true}
  let ext := {r with pageCount := count + r.pageCount}
  have left : Owns base start a := owns_mapRegion_new _ _ _ _ (Nat.pos_of_ne_zero z)
  have right : Owns base (start+count) r := owns_mapRegion_apart own start a _ (Or.inl (Nat.le_refl _))
  let grown := {base with regions := (base.regions.erase (start+count)).insert start ext}
  refine ⟨grown,?_,?_⟩
  · have present : k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp := vm
    simp only [StackGrowth.grow,beq_iff_eq,z,ite_false,KernelData.space?,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
      Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,present,Option.map_some]
    rw [left.1,right.1]
    cases r
    simp_all [a,ext,grown,base,AddressSpace.Region.mayMerge,AddressSpace.BackingKind.advance]
  · refine ⟨Std.TreeMap.getElem?_insert_self,by dsimp [ext]; omega,?_⟩
    intro j t hit different
    change ((base.regions.erase (start+count)).insert start ext)[j]? = some t at hit
    rw [Std.TreeMap.getElem?_insert,if_neg (fun eq => different (Nat.compare_eq_eq.mp eq).symm),
      Std.TreeMap.getElem?_erase] at hit
    split at hit
    · contradiction
    · rename_i ne
      have one := left.2.2 j t hit different
      have jne : j ≠ start+count := fun eq => ne (Nat.compare_eq_eq.mpr eq.symm)
      have two := right.2.2 j t hit jne
      change j+t.pageCount ≤ start ∨ start+(count+r.pageCount) ≤ j
      change j+t.pageCount ≤ start ∨ start+count ≤ j at one
      have pos := right.2.1
      have otherPos : 0 ≤ t.pageCount := Nat.zero_le _
      omega
open LinuxUser.Syscalls.Memory in
theorem gate_mmap_placement (space : AddressSpace) (capFloor : Nat) :
    Mmap.validatePlacement space capFloor ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩
      0x800000000000 = some Errno.ENOMEM  := by
  let a : Mmap.Arguments := ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩
  change Mmap.validatePlacement space capFloor a _ = _
  have len : (a.length == 0) = false := by decide +kernel
  have small : ¬ Range.byteLength a.length > a.addressLimit := by decide +kernel
  have raw : a.fixedAddressError? 0x800000000000 = none := by decide +kernel
  have past : 0x800000000000 + Range.byteLength a.length > Range.taskSize := by decide +kernel
  simp only [Mmap.validatePlacement,len,Bool.false_eq_true,ite_false,small,raw,Option.filter_none,past,ite_true]
open LinuxUser.Syscalls.Memory in
theorem gate_mmap_effect (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace) :
    let a : Mmap.Arguments := ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩
    ∀ c : Mmap.Choice sp k.placementFloor a (Mmap.Form.ofAnonymous a),
      ∃ result, Mmap.effect k id sp a c = .returning result k := by
  intro a c
  have fixed : a.fixed = true := by decide +kernel
  have repl : a.replaces = false := by decide +kernel
  have off : ¬ a.offset.toNat % BackingStore.pageSize != 0 := by decide +kernel
  have validate : Mmap.validate sp k.capMmapFloor a 0x800000000000 = some Errno.ENOMEM := by
    simp only [a,Mmap.validate,gate_mmap_placement]
  cases c with
  | failed error allowed => exact ⟨error.result,by simp [Mmap.effect,Mmap.Choice.resolve,off,repl]⟩
  | failedAfterUnmap error replace allowed => simp [repl] at replace
  | allocated addr =>
    obtain ⟨addr,legal⟩ := addr
    have hint : a.addressHint.toNat = 0x800000000000 := by decide +kernel
    have selected : addr = a.addressHint.toNat := by simpa only [Mmap.Arguments.Candidate,fixed,ite_true] using legal
    have eq : addr = 0x800000000000 := selected.trans (by decide +kernel)
    subst addr
    exact ⟨Errno.ENOMEM.result,by simp [Mmap.effect,Mmap.Choice.resolve,off,hint,validate]⟩
open LinuxUser.Syscalls.Memory in
theorem gate_mmap_body {c last : Context} {v : BitVec 64}
    (ran : (Mmap.execute ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩).run c = .ok (v,last)) :
    last.kernel = c.kernel := by
  let a : Mmap.Arguments := ⟨0x800000000000,0x1000,0,0x100022,0xffffffffffffffff,0⟩
  apply anonMmapResultWith (P := fun k => k = c.kernel) (args := a) (by decide +kernel) (Or.inl (by decide +kernel)) _ ran
  intro id sp choice
  obtain ⟨result,same⟩ := gate_mmap_effect c.kernel id sp choice
  rw [same]
  rfl

theorem ParentPageAt.beforeFork {k u : KernelData} {child : AddressSpaceId} {parent : AddressSpace}
    {select addr pb} (peer : child ≠ ⟨0⟩)
    (spaces : u.spaces = k.spaces.insert child (parent.duplicate k.backing).1)
    (page : ParentPageAt select u addr pb) : ParentPageAt select k addr pb := by
  apply page.of_parent_space
  unfold KernelData.space?
  rw [spaces,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    cases child with
    | mk n =>
      have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by cases a; cases b; simp [compare,instOrdAddressSpaceId.ord]
      rw [cmp] at eq
      exact (peer (congrArg AddressSpaceId.mk (Nat.compare_eq_eq.mp eq))).elim
  · rfl


end ProvableZdr.Gate.Proof
