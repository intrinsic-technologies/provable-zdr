import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedControl
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls.Memory

/-- A live child owns its selected space. PID 1 always selects space zero. -/
def OwnerSpace (k : KernelData) (sid : AddressSpaceId) : Prop :=
  sid = ⟨0⟩ ∨ ∃ id t, id ≠ pid1 ∧ k.task? id = some t ∧ t.space = sid ∧ t.holdsResources = true

theorem owned_modifySpace {k : KernelData} {slot : AddressSpaceId} (old : ModelMappingOwned k)
    (owner : OwnerSpace k slot) (f : AddressSpace → AddressSpace) :
    ModelMappingOwned (k.modifySpace slot f) := by
  intro sid sp row pair mem pg kind file
  by_cases same : slot = sid
  · subst sid; exact owner
  · change (k.spaces.modify slot f)[sid]? = some sp at row
    rw [Std.TreeMap.getElem?_modify, ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)] at row
    exact old sid sp row pair mem pg kind file

private theorem fill_tables (k : KernelData) (file : FileId) (indices : List Nat) :
    let u := k.fillHoles file indices
    u.spaces = k.spaces ∧ u.tasks = k.tasks := by
  induction indices generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    change (KernelData.fillHoles _ file tail).spaces = _ ∧ (KernelData.fillHoles _ file tail).tasks = _
    obtain ⟨spaces,tasks⟩ := ih _
    rw [spaces,tasks]
    split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

/-- syncFile rewrites page contents and file-state tags at existing indices. It keeps
the region selecting each page and the set of tasks that can own the mapping. -/
theorem owned_syncFile {k : KernelData} (old : ModelMappingOwned k) (file : FileId) :
    ModelMappingOwned (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  generalize hx : k.fillHoles file _ = v
  obtain ⟨spaces,tasks⟩ : v.spaces = k.spaces ∧ v.tasks = k.tasks := hx ▸ fill_tables ..
  split
  · intro sid sp row pair mem pg tag model
    by_cases owner : OwnerSpace k sid
    · simpa only [OwnerSpace, KernelData.task?, tasks] using owner
    have absence : OmitsModel k sid := fun prior was m inside page kind eq =>
      owner (old sid prior was m inside page kind eq)
    apply False.elim
    refine (mapped_iff (sid := sid)).mpr ?_ sp row pair mem pg tag model
    · intro sp target p data hit f region selected
      change (v.spaces.map _)[sid]? = some sp at target
      rw [Std.TreeMap.getElem?_map,Option.map_eq_some_iff] at target
      obtain ⟨prior, was, rfl⟩ := target
      change (prior.pages.map _)[p]? = some data at hit
      rw [Std.TreeMap.getElem?_map,Option.map_eq_some_iff] at hit
      obtain ⟨before, atPage, _⟩ := hit
      exact mapped_iff.mp absence prior (by change k.spaces[sid]? = _; rwa [spaces] at was) atPage selected
  · simpa only [ModelMappingOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old

theorem owned_truncateContents {k : KernelData} (old : ModelMappingOwned k) (file size) :
    ModelMappingOwned (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  repeat' first | exact old | (apply owned_syncFile; exact old) | split

theorem owned_truncate {k : KernelData} (old : ModelMappingOwned k) (file size creds) :
    ModelMappingOwned (k.truncateFile file size creds) := by
  unfold KernelData.truncateFile
  split
  · exact old
  · exact owned_truncateContents old file size

theorem owned_filePages {k : KernelData} {slot : AddressSpaceId} (old : ModelMappingOwned k)
    (owner : OwnerSpace k slot) (args : Mmap.Arguments) (file address mayWrite populated) :
    ModelMappingOwned (Mmap.mapFilePages k slot args file address mayWrite populated) := by
  apply Start.owned ⟨_, .refl, StoreEdits.pages ..⟩
  exact owned_syncFile (owned_modifySpace old owner _) file

namespace MapCall
open LinuxUser.Syscalls Walk Memory.Mmap

private def From {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ {c last v}, c.kernel = k → op.run c = .ok (v,last) → ModelMappingOwned last.kernel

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

private theorem effect {k : KernelData} (e : Syscalls.Effect) (h : ModelMappingOwned e.kernel) :
    From k (applyEffect e) := by rintro _ _ _ _ ⟨⟩; exact h

private theorem stop {k : KernelData} {α : Type} (e : Stop) : From k (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem stopBind {k} {α β : Type} (e : Stop) (f : α → SysM β) : From k ((throw e : SysM α) >>= f) := by
  intro c last v _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

private theorem resolve {α : Type} {sp minimum args form k slot} (old : ModelMappingOwned k)
    (owner : OwnerSpace k slot) (choice : Choice sp minimum args form) (check : Nat → Option Errno)
    (failed : Syscalls.Effect → α) (success : Nat → α) (pred : α → Prop)
    (onFailure : ∀ e, ModelMappingOwned e.kernel → pred (failed e)) (onSuccess : ∀ a, pred (success a)) :
    pred (choice.resolve k slot check failed success) := by
  cases choice <;> simp only [Choice.resolve] <;>
    repeat' first
      | (apply onFailure; dsimp only [Syscalls.Effect.returning]; repeat' first | exact old | exact owned_modifySpace old owner _ | split)
      | apply onSuccess
      | split

private theorem failedFile {k slot} (old : ModelMappingOwned k) (owner : OwnerSpace k slot) (sp args src)
    (choice : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k slot sp args src choice = .error failure) : ModelMappingOwned failure.kernel := by
  cases src <;> cases choice <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Syscalls.Effect.returning]; repeat' first | exact old | exact owned_modifySpace old owner _ | split)
    | split at bad

theorem fresh {k slot} (old : ModelMappingOwned k) (owner : OwnerSpace k slot) (a b c d e) :
    ModelMappingOwned (k.mapFreshPages slot a b c d e) := by
  unfold KernelData.mapFreshPages
  apply owned_modifySpace <;> first | exact old | exact owner

private theorem anonymous {k slot} (old : ModelMappingOwned k) (owner : OwnerSpace k slot) (space args)
    (choice : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    ModelMappingOwned (Mmap.effect k slot space args choice).kernel := by
  unfold Mmap.effect
  split
  · exact old
  · apply resolve old owner choice _ id _ (fun e => ModelMappingOwned e.kernel) (fun _ h => h)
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
private theorem file {k : KernelData} {t : Task} (old : ModelMappingOwned k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args) : From k (executeFile args) := by
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check.
  cases sup : fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply effect; exact old)
    | (apply effect; exact owned_filePages old owner _ _ _ _ _)
    | (apply effect; exact failedFile old owner _ _ _ _ (by assumption))
    | map_step

set_option maxHeartbeats 1000000 in
private theorem withoutDriver {k tab} {t : Task} (old : ModelMappingOwned k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args) (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) :
    From k (executeDriverWithoutMmap args d) := by
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply effect; exact old)
    | (apply effect; apply resolve old owner _ _ id _ (fun e => ModelMappingOwned e.kernel)
        (fun _ h => h) (fun _ => old))
    | map_step

private theorem driver {k : KernelData} {t : Task} (old : ModelMappingOwned k) (cur : k.currentTask? = some t)
    (owner : OwnerSpace k t.space) (args opened noExec mapping) : From k (executeDriverMapping args opened noExec mapping) := by
  have failed {sp minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) {e}
      (bad : ch.resolve k t.space test Except.error Except.ok = .error e) : ModelMappingOwned e.kernel :=
    resolve old owner ch test (Except.error (α := Nat)) Except.ok (fun res => res = .error e → ModelMappingOwned e.kernel)
      (fun _ h eq => by cases eq; exact h) (fun _ eq => nomatch eq) bad
  unfold executeDriverMapping
  repeat' first
    | (apply effect; exact old)
    | (apply effect; exact failed _ _ (by assumption))
    | (apply effect; exact owned_modifySpace old owner _)
    | map_step

set_option maxHeartbeats 2000000 in
theorem handler {k : KernelData} {t : Task} (old : ModelMappingOwned k) (cur : k.currentTask? = some t)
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
    (owned : ∀ {last v}, (f raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) → ModelMappingOwned last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ModelMappingOwned r.kernel := by
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return which ran
  have safe := (frame (DescriptorOps.refl free) body).free
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ safe.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact eq ▸ owned body

private theorem protect {k slot} (old : ModelMappingOwned k) (owner : OwnerSpace k slot) (sp args choice) :
    ModelMappingOwned (Mprotect.effect k slot sp args choice).kernel := by
  unfold Mprotect.effect Mprotect.protect
  repeat' first
    | exact old
    | exact owned_modifySpace old owner _
    | exact owned_modifySpace (owned_modifySpace old owner _) owner _
    | split

private theorem unmap {k slot sp} (old : ModelMappingOwned k) (owner : OwnerSpace k slot) (args)
    (choice : Munmap.Choice sp args) : ModelMappingOwned (Munmap.effect k slot args choice).kernel := by
  cases choice <;> cases valid : Munmap.valid args <;>
    simp only [Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true, Syscalls.Effect.returning] <;>
    first | exact old | exact owned_modifySpace old owner _

/-- The four memory-management calls edit the selected caller's space. Any
other space touched by a file synchronization keeps its existing file regions. -/
theorem dispatch {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ModelMappingOwned s.external) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ModelMappingOwned r.kernel := by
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
    have keep := Procs.break_body_at (S := fun k => ModelMappingOwned k ∧ OwnerSpace k call.task.space)
      (c := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) ⟨old,owner⟩ (args := .decode (Engine.syscallArguments call.entry.context)) (last := last) (v := v)
    apply And.left (keep ?_ ?_ body)
    · intro t sel k f h
      cases Option.some.inj (sel.symm.trans cur)
      exact ⟨owned_modifySpace h.1 h.2 _, h.2⟩
    · intro t sel k a n perm h
      cases Option.some.inj (sel.symm.trans cur)
      exact ⟨fresh h.1 h.2 _ _ _ _ _, h.2⟩

end MapCall

end ProvableZdr.Gate.Proof.Sub.KfFields
