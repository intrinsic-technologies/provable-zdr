import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidControl
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls.Memory

/-- A live child owns its selected space. PID 1 always selects space zero. -/
def OwnerSpace (k : KernelData) (sid : AddressSpaceId) : Prop :=
  sid = ⟨0⟩ ∨ ∃ id t, id ≠ pid1 ∧ k.task? id = some t ∧ t.space = sid ∧ t.holdsResources = true

/-- The space edits of the memory calls: endpoint splits, unmapping, protection, a mapping whose
pages show their file (no backing yet, or a driver's pages), and a program-break update. -/
macro "good_edit" : tactic => `(tactic| (intro sp g; first
  | exact g.splitRange _ _
  | exact g.unmapPages _ _
  | exact g.protectPages _ _ _
  | exact g.lockPages _ _ _
  | exact g.mapRegion _ _ _ (fun _ _ _ => rfl)
  | exact g.mapPages _ _ _ _ _ _
  | exact Good.of_same g rfl rfl))

theorem valid_modifySpace {k : KernelData} {slot : AddressSpaceId} (old : SpacesValid k)
    (_owner : OwnerSpace k slot) (f : AddressSpace → AddressSpace)
    (keeps : ∀ sp, Good sp → Good (f sp) := by good_edit) :
    SpacesValid (k.modifySpace slot f) :=
  old.modifySpace slot f (fun sp _ g => keeps sp g)

theorem valid_syncFile {k : KernelData} (old : SpacesValid k) (file : FileId) :
    SpacesValid (k.syncFile file) :=
  old.syncFile file

theorem valid_truncateContents {k : KernelData} (old : SpacesValid k) (file size) :
    SpacesValid (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  repeat' first | exact old | (apply valid_syncFile; exact old) | split

theorem valid_truncate {k : KernelData} (old : SpacesValid k) (file size creds) :
    SpacesValid (k.truncateFile file size creds) := by
  unfold KernelData.truncateFile
  split
  · exact old
  · exact valid_truncateContents old file size

theorem valid_filePages {k : KernelData} {slot : AddressSpaceId} (old : SpacesValid k)
    (owner : OwnerSpace k slot) (args : Mmap.Arguments) (file address mayWrite populated) :
    SpacesValid (Mmap.mapFilePages k slot args file address mayWrite populated) := by
  apply start_valid ⟨_, .refl, StoreEdits.pages ..⟩
  exact valid_syncFile (valid_modifySpace old owner _) file

namespace ValidBrk
open LinuxUser.Syscalls Files.WriteActions.KernelKeeps

local macro "mapping_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.space
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- lean-x86: brk reads its outcome through `Memory.Brk.Choice.read`; the data-limit
refusal is pure. -/
private theorem brk_choice (unresolved crosses : Bool) :
    Walk.Reads (LinuxUser.Syscalls.Memory.Brk.Choice.read unresolved crosses) := by
  unfold LinuxUser.Syscalls.Memory.Brk.Choice.read
  repeat' reads_step

set_option maxHeartbeats 2000000 in
/-- The brk handler splits, unmaps or maps fresh pages in its caller's space and moves the
program break: every space stays valid. -/
theorem brk_valid {c last : Context} {args v} (old : SpacesValid c.kernel)
    (ran : (Brk.execute args).run c = .ok (v,last)) : SpacesValid last.kernel := by
  unfold Brk.execute at ran
  obtain ⟨t, mid, first, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getCurrentTask first
  have update (f : KernelData → KernelData) (keep : ∀ k, SpacesValid k → SpacesValid (f k)) :
      Files.WriteActions.KernelKeeps SpacesValid (modifyKernel f) := by
    rintro _ _ _ h ⟨⟩; exact keep _ h
  suffices keep : Files.WriteActions.KernelKeeps SpacesValid _ from keep old rest
  repeat' first
    | (apply update; intro k h; first
        | exact h.modifySpace _ _ (fun _ _ g => g.splitRange _ _)
        | exact h.unmapPages _ _ _
        | exact h.mapFreshPages _ _ _ _ _ _
        | exact h.modifySpace _ _ (fun _ _ g => Good.of_same g rfl rfl))
    | with_reducible exact Procs.action_read (brk_choice ..)
    | with_reducible exact getState
    | mapping_step

end ValidBrk

namespace ValidMap
open LinuxUser.Syscalls Walk Memory.Mmap

private def From {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ {c last v}, c.kernel = k → op.run c = .ok (v,last) → SpacesValid last.kernel

private theorem readBind {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (read : Reads op) (rest : ∀ v, From k (f v)) : From k (op >>= f) := by
  intro c last v src ran
  obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
  exact rest v ((read first).trans src) tail

private theorem knownTask {k : KernelData} {α : Type} {t : Task} {f : Task → SysM α}
    (selected : k.currentTask? = some t) (rest : From k (f t)) : From k (getCurrentTask >>= f) := by
  intro c last v src ran
  obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,found⟩ := run_getCurrentTask first
  cases Option.some.inj ((src ▸ found).symm.trans selected)
  exact rest src tail

private theorem inspect {k : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, c.kernel = k → From k (f c)) : From k (get >>= f) := by
  intro c last v src ran
  exact rest c src src (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

private theorem effect {k : KernelData} (e : Syscalls.Effect) (h : SpacesValid e.kernel) :
    From k (applyEffect e) := by rintro _ _ _ _ ⟨⟩; exact h

private theorem stop {k : KernelData} {α : Type} (e : Stop) : From k (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem stopBind {k} {α β : Type} (e : Stop) (f : α → SysM β) : From k ((throw e : SysM α) >>= f) := by
  intro c last v _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

private theorem resolve {α : Type} {sp minimum args form k slot} (old : SpacesValid k)
    (owner : OwnerSpace k slot) (choice : Choice sp minimum args form) (check : Nat → Option Errno)
    (failed : Syscalls.Effect → α) (success : Nat → α) (pred : α → Prop)
    (onFailure : ∀ e, SpacesValid e.kernel → pred (failed e)) (onSuccess : ∀ a, pred (success a)) :
    pred (choice.resolve k slot check failed success) := by
  cases choice <;> simp only [Choice.resolve] <;>
    repeat' first
      | (apply onFailure; dsimp only [Syscalls.Effect.returning]; repeat' first | exact old | exact valid_modifySpace old owner _ | split)
      | apply onSuccess
      | split

private theorem failedFile {k slot} (old : SpacesValid k) (owner : OwnerSpace k slot) (sp args src)
    (choice : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k slot sp args src choice = .error failure) : SpacesValid failure.kernel := by
  cases src <;> cases choice <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Syscalls.Effect.returning]; repeat' first | exact old | exact valid_modifySpace old owner _ | split)
    | split at bad

theorem fresh {k slot} (old : SpacesValid k) (_owner : OwnerSpace k slot) (a b c d e) :
    SpacesValid (k.mapFreshPages slot a b c d e) :=
  old.mapFreshPages slot a b c d e

private theorem anonymous {k slot} (old : SpacesValid k) (owner : OwnerSpace k slot) (space args)
    (choice : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    SpacesValid (Mmap.effect k slot space args choice).kernel := by
  unfold Mmap.effect
  split
  · exact old
  · apply resolve old owner choice _ id _ (fun e => SpacesValid e.kernel) (fun _ h => h)
    exact fun _ => fresh old owner _ _ _ _ _

local macro "choiceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.choiceRead)
local macro "sourceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.sourceRead)
local macro "countRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.countRead)
local macro "methodRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.methodRead)

local macro "map_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply stopBind
  | with_reducible apply stop
  | rw [pure_bind]
  | with_reducible refine knownTask (k := _) (t := _) (by assumption) ?_
  | with_reducible refine inspect (fun c same => ?_); try rw [same]
  | with_reducible refine readBind (choiceRead _ _ _ _) (fun _ => ?_)
  | with_reducible refine readBind (sourceRead _ _ _) (fun _ => ?_)
  | with_reducible refine readBind (countRead _ _) (fun _ => ?_)
  | with_reducible refine readBind (Reads.descriptor ..) (fun _ => ?_)
  | with_reducible refine readBind (methodRead _ (by assumption) _) (fun _ => ?_)
  | with_reducible refine readBind Reads.space (fun _ => ?_)
  | with_reducible refine readBind Reads.table (fun _ => ?_)
  | with_reducible apply stop
  | split)

set_option maxHeartbeats 3200000 in
private theorem file {k : KernelData} {t : Task} (old : SpacesValid k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args) : From k (executeFile args) := by
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check.
  cases sup : fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply effect; exact old)
    | (apply effect; exact valid_filePages old owner _ _ _ _ _)
    | (apply effect; exact failedFile old owner _ _ _ _ (by assumption))
    | map_step

set_option maxHeartbeats 1000000 in
private theorem withoutDriver {k tab} {t : Task} (old : SpacesValid k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args) (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) :
    From k (executeDriverWithoutMmap args d) := by
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply effect; exact old)
    | (apply effect; apply resolve old owner _ _ id _ (fun e => SpacesValid e.kernel)
        (fun _ h => h) (fun _ => old))
    | map_step

private theorem driver {k : KernelData} {t : Task} (old : SpacesValid k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args opened noExec mapping) : From k (executeDriverMapping args opened noExec mapping) := by
  have failed {sp minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) {e}
      (bad : ch.resolve k t.space test Except.error Except.ok = .error e) : SpacesValid e.kernel :=
    resolve old owner ch test (Except.error (α := Nat)) Except.ok (fun res => res = .error e → SpacesValid e.kernel)
      (fun _ h eq => by cases eq; exact h) (fun _ eq => nomatch eq) bad
  unfold executeDriverMapping
  repeat' first
    | (apply effect; exact old)
    | (apply effect; exact failed _ _ (by assumption))
    | (apply effect; exact valid_modifySpace old owner _)
    | map_step

set_option maxHeartbeats 2000000 in
theorem handler {k : KernelData} {t : Task} (old : SpacesValid k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args) : From k (Mmap.execute args) := by
  unfold Mmap.execute
  repeat' first
    | (apply effect; exact anonymous old owner _ _ _)
    | with_reducible exact withoutDriver old cur owner _ _
    | with_reducible exact driver old cur owner _ _ _ _
    | with_reducible exact file old cur owner _
    | map_step

theorem pending_owner {h s w tid} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external tid) : OwnerSpace s.external call.task.space := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  by_cases parent : tid = pid1
  · subst tid
    exact .inl (inv.endpoint.refined.machine.images.taskSpace _ found)
  · exact .inr ⟨tid, _, parent, found, rfl, by simp [Task.holdsResources,Task.exitWork,phase]⟩

theorem returning {k : KernelData} {nr raw answers cpu r} {f : RawArguments → SysM (BitVec 64)}
    (free : VM.NoKvm k) (which : catalog.lookup nr = some (Handler.returning f))
    (frame : Files.WriteActions.KernelKeeps (DescriptorOps k) (f raw))
    (owned : ∀ {last v}, (f raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) → SpacesValid last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SpacesValid r.kernel := by
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return which ran
  have safe := (frame (DescriptorOps.refl free) body).free
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ safe.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact eq ▸ owned body

private theorem protect {k slot} (old : SpacesValid k) (owner : OwnerSpace k slot) (sp args choice) :
    SpacesValid (Mprotect.effect k slot sp args choice).kernel := by
  unfold Mprotect.effect Mprotect.protect
  repeat' first
    | exact old
    | exact valid_modifySpace old owner _
    | exact valid_modifySpace (valid_modifySpace old owner _) owner _
    | split

private theorem unmap {k slot sp} (old : SpacesValid k) (owner : OwnerSpace k slot) (args)
    (choice : Munmap.Choice sp args) : SpacesValid (Munmap.effect k slot args choice).kernel := by
  cases choice <;> cases valid : Munmap.valid args <;>
    simp only [Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true, Syscalls.Effect.returning] <;>
    first | exact old | exact valid_modifySpace old owner _

/-- The four memory-management calls edit the selected caller's space. Any
other space touched by a file synchronization keeps its existing file regions. -/
theorem dispatch {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SpacesValid s.external) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    SpacesValid r.kernel := by
  obtain ⟨sel,found,_⟩ := pendingSyscall_lookup call
  have cur : s.external.currentTask? = some call.task := by simpa only [KernelData.currentTask?,sel,Option.bind_some] using found
  have owner := pending_owner inv call
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact returning mi.pid1.noKvm (f := fun raw => Mmap.execute (.decode raw)) rfl
      (Procs.MmapCall.body_preserves DescriptorOps.memory DescriptorOps.syncFile _)
      (fun body => handler old cur owner _ rfl body) ran
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    apply returning mi.pid1.noKvm (f := fun raw => Mprotect.execute (.decode raw)) rfl
      (Procs.protect_body_preserves DescriptorOps.memory _) _ ran
    intro last v body
    apply mprotect_result_at _ body
    intro t sp ch sel
    cases Option.some.inj (sel.symm.trans cur)
    exact protect old owner sp _ ch
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    apply returning mi.pid1.noKvm (f := fun raw => Munmap.execute (.decode raw)) rfl
      (Procs.unmap_body_preserves DescriptorOps.memory _) _ ran
    intro last v body
    apply munmap_result_at _ body
    intro t sp ch sel
    cases Option.some.inj (sel.symm.trans cur)
    exact unmap old owner _ ch
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    apply returning mi.pid1.noKvm (f := fun raw => Brk.execute (.decode raw)) rfl
      (Procs.break_body_preserves DescriptorOps.memory _) _ ran
    intro last v body
    exact ValidBrk.brk_valid old body

end ValidMap

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
