import ProvableZdr.Llama2c.Pipe.Site
import ProvableZdr.Llama2c.Pipe.Queue
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- Updating epoll ready lists preserves every pipe open description and the
reader/writer tests, including a reader that is outside the caller's fd table. -/
private theorem file_epolls {files : OpenFileTable} {id : OpenFileId} {pid : PipeId}
    {status : BitVec 32} (f : Epoll.State → Epoll.State)
    (held : files.openFiles.get? id = some (pipeFile pid status)) :
    (files.mapEpolls f).openFiles.get? id = some (pipeFile pid status) := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  rw [Std.TreeMap.get?_eq_getElem?] at held
  rw [held]; rfl

private theorem endpoints_epolls (k : KernelData) (f : Epoll.State → Epoll.State) (id : PipeId) :
    let u := {k with openFiles := k.openFiles.mapEpolls f}
    u.pipeHasReader id = k.pipeHasReader id ∧ u.pipeHasWriter id = k.pipeHasWriter id := by
  -- A reader is a modeled description or one held outside the model (lean-x86); epoll
  -- updates change neither.
  constructor
  · simp only [KernelData.pipeHasReader, OpenFileTable.mapEpolls, Std.TreeMap.toList_map, List.any_map]
    congr 2
    funext e; rcases e with ⟨id,opened⟩; rcases opened with ⟨target,off,status⟩
    cases target <;> rfl
  · simp only [KernelData.pipeHasWriter, OpenFileTable.mapEpolls, Std.TreeMap.toList_map, List.any_map]
    congr 1
    funext e; rcases e with ⟨id,opened⟩; rcases opened with ⟨target,off,status⟩
    cases target <;> rfl

/-- A new pipe table keeps each pipe's readers held outside the model (`externalReaders`,
lean-x86), which `pipeHasReader` counts. -/
def KeepsReaders (k : KernelData) (qs : Std.TreeMap PipeId LinuxUser.Pipe) : Prop :=
  ∀ id, (qs.get? id).map (·.externalReaders) = (k.pipe? id).map (·.externalReaders)

/-- Replacing one pipe by one with the same outside readers keeps them all. -/
theorem KeepsReaders.insert {k : KernelData} {id : PipeId} {q next : LinuxUser.Pipe}
    (found : k.pipe? id = some q) (same : next.externalReaders = q.externalReaders) :
    KeepsReaders k (k.pipes.insert id next) := by
  intro i
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    simp [found, same]
  · simp [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?]

/-- Post-handler facts needed to carry the physical endpoint frame through a visible return.
An epoll or backing update can change the kernel while preserving all of these observations. -/
structure PipeEffects (k u : KernelData) : Prop where
  current : u.current = k.current
  tasks : u.tasks = k.tasks
  tables : u.fileTables = k.fileTables
  files : ∀ id pid status, k.openFiles.openFiles.get? id = some (pipeFile pid status) →
    u.openFiles.openFiles.get? id = some (pipeFile pid status)
  readers : ∀ id, u.pipeHasReader id = k.pipeHasReader id
  writers : ∀ id, u.pipeHasWriter id = k.pipeHasWriter id
  ttys : u.ttys = k.ttys

theorem PipeEffects.refl (k : KernelData) : PipeEffects k k :=
  ⟨rfl,rfl,rfl,fun _ _ _ h => h,fun _ => rfl,fun _ => rfl,rfl⟩

theorem PipeEffects.trans {k u v} (a : PipeEffects k u) (b : PipeEffects u v) : PipeEffects k v :=
  ⟨b.current.trans a.current,b.tasks.trans a.tasks,b.tables.trans a.tables,
    fun id pid status h => b.files id pid status (a.files id pid status h),
    fun i => (b.readers i).trans (a.readers i),fun i => (b.writers i).trans (a.writers i),
    b.ttys.trans a.ttys⟩

theorem PipeEffects.store (k : KernelData) (bk : BackingStore) (qs : Std.TreeMap PipeId LinuxUser.Pipe)
    (keeps : KeepsReaders k qs) :
    PipeEffects k {k with backing := bk, pipes := qs} := by
  refine ⟨rfl,rfl,rfl,fun _ _ _ h => h,fun id => ?_,fun _ => rfl,rfl⟩
  have outside := congrArg (Option.any (· != 0)) (keeps id)
  simp only [Option.any_map] at outside
  simp only [KernelData.pipeHasReader]
  congr 1

theorem PipeEffects.epolls (k : KernelData) (f : Epoll.State → Epoll.State) :
    PipeEffects k {k with openFiles := k.openFiles.mapEpolls f} :=
  ⟨rfl,rfl,rfl,fun _ _ _ => file_epolls f,fun i => (endpoints_epolls k f i).1,
    fun i => (endpoints_epolls k f i).2,rfl⟩

theorem PipeEffects.frame {l : Launch} {s : KernelState} {u : KernelData}
    (h : PipeEffects s.external u) (frame : PipeFrame l s)
    (src : ∃ q, u.pipe? l.ports.source = some q)
    (sink : ∃ q, u.pipe? l.ports.sink = some q ∧ Packed q) :
    PipeFrame l {s with external := u} := by
  have sameTask (id : Tid) : u.task? id = s.external.task? id := by simp [KernelData.task?, h.tasks]
  have sameFiles (id : FileTableId) : u.fileTable? id = s.external.fileTable? id := by simp [KernelData.fileTable?, h.tables]
  have kept (fd : DescriptorNumber) (pid : PipeId) (status : BitVec 32)
      (file : descriptorFile? s l.tid fd = some (pipeFile pid status)) :
      descriptorFile? {s with external := u} l.tid fd = some (pipeFile pid status) := by
    simp only [descriptorFile?, sameTask, sameFiles, Option.bind_eq_bind] at file ⊢
    cases task : s.external.task? l.tid <;> simp only [task,Option.bind_some,Option.bind_none,reduceCtorEq] at file ⊢
    rename_i t
    cases tb : s.external.fileTable? t.fileTable <;> simp only [tb,Option.bind_some,Option.bind_none,reduceCtorEq] at file ⊢
    rename_i table
    cases entry : table.descriptors.get? fd <;> simp only [entry,Option.bind_some,Option.bind_none,reduceCtorEq] at file ⊢
    exact h.files _ _ _ file
  refine ⟨kept _ _ _ frame.stdin, kept _ _ _ frame.stdout, kept _ _ _ frame.stderr, ?_,
    src, (h.writers _).trans frame.closed, sink, (h.readers _).trans frame.reader⟩
  intro fd mem
  simpa only [descriptionId?, sameTask, sameFiles] using frame.identities fd mem

/-- Updating epoll state preserves the absence of KVM objects needed for driver release. -/
theorem noKvm_epolls {k : KernelData} (h : NoKvm k) (f : Epoll.State → Epoll.State) :
    NoKvm {k with openFiles := k.openFiles.mapEpolls f} := by
  refine ⟨?_,h.vms⟩
  intro id file found obj
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
  cases got : k.openFiles.openFiles[id]? with
  | none => simp [got] at found
  | some opened =>
    have held := h.files id opened (by rw [Std.TreeMap.get?_eq_getElem?]; exact got) obj
    simp only [got,Option.map_some,Option.some.injEq] at found
    subst file
    cases opened with
    | mk target off status =>
      cases target <;> first | exact held | simp [OpenTarget.testEpoll]

end ProvableZdr.Llama2c.Pipe
