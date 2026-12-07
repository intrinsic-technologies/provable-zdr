import ProvableZdr.Gate.TraceProofs.ProjectionDecisions
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Agreement of the engine's open descriptions

`OpenAgree tid j s`: each open solo descriptor names an open joint description at the same fd,
with the same offset and status flags. Read, readv and lseek on the model and
tokenizer files consume it. `LiveOpen` adds it to `LiveFiles`; the generated-step frames
(byte stores, trap records, phase changes, stack growth) keep it, and it reads the joint
machine only through `engineSocketView`'s descriptions. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

expose_eqn LinuxUserProofs.Process.SocketProjection LinuxUserProofs.EngineProjection.frameFile as frameFile_eq

structure OpenAgree (tid : Tid) (j s : KernelData) : Prop where
  fromSolo : ∀ {jt st : Task} {jtab stab : FileTable} {fd : Nat} {se : DescriptorEntry} {sf : OpenFile},
    j.task? tid = some jt → s.task? tid = some st →
    j.fileTable? jt.fileTable = some jtab → s.fileTable? st.fileTable = some stab →
    stab.descriptors[fd]? = some se → s.openFiles.openFiles.get? se.openFileId = some sf →
    ∃ je jf, jtab.descriptors[fd]? = some je ∧ j.openFiles.openFiles.get? je.openFileId = some jf ∧
      jf.offset = sf.offset ∧ jf.status = sf.status

theorem OpenAgree.agree {tid j s} (h : OpenAgree tid j s) : ∀ {jt st : Task} {jtab stab : FileTable} {fd : Nat} {je se : DescriptorEntry} {jf sf : OpenFile},
    j.task? tid = some jt → s.task? tid = some st →
    j.fileTable? jt.fileTable = some jtab → s.fileTable? st.fileTable = some stab →
    jtab.descriptors[fd]? = some je → stab.descriptors[fd]? = some se →
    j.openFiles.openFiles.get? je.openFileId = some jf → s.openFiles.openFiles.get? se.openFileId = some sf →
    jf.offset = sf.offset ∧ jf.status = sf.status := by
  intro jt st jtab stab fd je se jf sf jtAt stAt jtable stable jslot sslot jfile sfile
  obtain ⟨entry,file,slot,opened,fields⟩ := h.fromSolo jtAt stAt jtable stable sslot sfile
  cases Option.some.inj (slot.symm.trans jslot)
  cases Option.some.inj (opened.symm.trans jfile)
  exact fields

/-- The projected read needs descriptor presence even if the corresponding
open descriptions name pipes with different IDs. -/
theorem OpenAgree.present {tid : Tid} {j s : KernelState} (h : OpenAgree tid j.external s.external)
    {t table} (task : j.external.task? tid = some t) (atTable : j.external.fileTable? t.fileTable = some table)
    (fd : Nat) (present : (LinuxUserPrelude.descriptorFile? s tid fd).isSome = true) :
    (LinuxUserPrelude.descriptorFile? j tid fd).isSome = true := by
  obtain ⟨file,opened⟩ := Option.isSome_iff_exists.mp present
  simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at opened
  obtain ⟨other,atTask,fds,known,slot,atSlot,hit⟩ := opened
  obtain ⟨entry,jfile,held,available,_,_⟩ := h.fromSolo task atTask atTable known atSlot hit
  refine Option.isSome_iff_exists.mpr ⟨jfile,?_⟩
  simpa only [LinuxUserPrelude.descriptorFile?,task,atTable,Option.bind_eq_bind,Option.bind_some,
      Std.TreeMap.get?_eq_getElem?,held] using available

/-- The engine's task row and the descriptor tables of both kernels, and the open descriptions
up to offset and status, determine `OpenAgree`. -/
theorem OpenAgree.transport {tid} {j s u v : KernelData} (h : OpenAgree tid j s)
    (jt : ∀ t, u.task? tid = some t → ∃ t', j.task? tid = some t' ∧ t'.fileTable = t.fileTable)
    (st : ∀ t, v.task? tid = some t → ∃ t', s.task? tid = some t' ∧ t'.fileTable = t.fileTable)
    (jtab : ∀ id, u.fileTable? id = j.fileTable? id) (stab : ∀ id, v.fileTable? id = s.fileTable? id)
    (jfiles : ∀ id f, j.openFiles.openFiles.get? id = some f →
      ∃ g, u.openFiles.openFiles.get? id = some g ∧ g.offset = f.offset ∧ g.status = f.status)
    (sfiles : ∀ id f, v.openFiles.openFiles.get? id = some f →
      ∃ g, s.openFiles.openFiles.get? id = some g ∧ g.offset = f.offset ∧ g.status = f.status) :
    OpenAgree tid u v := by
  constructor
  intro a b ta tb fd y g ua vb tabA tabB yb gb
  obtain ⟨a', ja, fta⟩ := jt a ua
  obtain ⟨b', sb, ftb⟩ := st b vb
  rw [jtab, ← fta] at tabA
  rw [stab, ← ftb] at tabB
  obtain ⟨g', sg, go, gs⟩ := sfiles _ _ gb
  obtain ⟨x, f, xa, jf, fo, fs⟩ := h.fromSolo ja sb tabA tabB yb sg
  obtain ⟨f', present, off, status⟩ := jfiles _ _ jf
  exact ⟨x,f',xa,present,off.trans (fo.trans go),status.trans (fs.trans gs)⟩

private theorem same_files {k : KernelData} : ∀ id f, k.openFiles.openFiles.get? id = some f →
    ∃ g, k.openFiles.openFiles.get? id = some g ∧ g.offset = f.offset ∧ g.status = f.status :=
  fun _ f h => ⟨f, h, rfl, rfl⟩

theorem OpenAgree.setTask {tid} {j s : KernelData} {jt st : Task} (h : OpenAgree tid j s)
    (jl : j.task? tid = some jt) (sl : s.task? tid = some st) (u v : Task)
    (ju : u.fileTable = jt.fileTable) (sv : v.fileTable = st.fileTable) :
    OpenAgree tid (j.setTask tid u) (s.setTask tid v) := by
  refine h.transport ?_ ?_ (fun _ => by rfl) (fun _ => by rfl) (by exact same_files) (by exact same_files)
  · intro t ht
    simp only [task?_setTask, ite_true, Option.some.injEq] at ht
    subst ht
    exact ⟨jt, jl, ju.symm⟩
  · intro t ht
    simp only [task?_setTask, ite_true, Option.some.injEq] at ht
    subst ht
    exact ⟨st, sl, sv.symm⟩

/-- The descriptions seen through the socket view keep their offsets and flags. -/
theorem view_file_fields (k : KernelState) (id : OpenFileId) :
    ((engineSocketView k).file id).map (fun f => (f.offset, f.status)) =
      (k.external.openFiles.openFiles.get? id).map (fun f => (f.offset, f.status)) := by
  simp only [engineSocketView, Option.map_map]
  cases k.external.openFiles.openFiles.get? id with
  | none => rfl
  | some f =>
    simp only [Option.map_some, Function.comp, frameFile_eq]
    split <;> rfl

/-- `OpenAgree` depends on the joint machine only through its socket view. -/
theorem OpenAgree.view {tid} {j j' s : KernelState} (eq : engineSocketView j' = engineSocketView j)
    (h : OpenAgree tid j'.external s.external) : OpenAgree tid j.external s.external := by
  have machine := congrArg EngineSocketView.machine eq
  have task : ∀ t, j.external.task? tid = t → j'.external.task? tid = t := by
    intro t ht
    have := congrArg (fun m : KernelState => m.external.task? tid) machine
    exact this.trans ht
  apply h.transport _ (fun t ht => ⟨t, ht, rfl⟩) _ (fun _ => rfl) _ same_files
  · intro t ht
    exact ⟨t, task _ ht, rfl⟩
  · intro id
    exact (congrArg (fun m : KernelState => m.external.fileTable? id) machine).symm
  · intro id f hf
    have fields := (view_file_fields j' id).symm.trans
      ((congrArg (fun v : EngineSocketView => (v.file id).map (fun f => (f.offset, f.status))) eq).trans
        (view_file_fields j id))
    rw [hf] at fields
    cases hg : j.external.openFiles.openFiles.get? id with
    | none => rw [hg] at fields; cases fields
    | some g =>
      rw [hg] at fields
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at fields
      exact ⟨g, rfl, fields.1.symm, fields.2.symm⟩

theorem OpenAgree.write {tid} {j s : KernelData} (h : OpenAgree tid j s) (x : BitVec 64) (v : UInt8) :
    OpenAgree tid (X86.Machine.PhysicalMemory.write j x v) (X86.Machine.PhysicalMemory.write s x v) := by
  change OpenAgree tid (Machine.Platform.writeByte j x.toNat v) (Machine.Platform.writeByte s x.toNat v)
  rw [Memory.writeByte_eq j x.toNat v, Memory.writeByte_eq s x.toNat v]
  exact h.transport (fun t ht => ⟨t, ht, rfl⟩) (fun t ht => ⟨t, ht, rfl⟩) (fun _ => by rfl) (fun _ => by rfl)
    (by exact same_files) (by exact same_files)

private theorem grown_frame {k u : KernelData} {tid trap fails} (grown : Attempt.growStack? k tid trap fails = some u) :
    (∀ t, u.task? tid = some t → ∃ t', k.task? tid = some t' ∧ t'.fileTable = t.fileTable) ∧
      (∀ id, u.fileTable? id = k.fileTable? id) ∧ u.openFiles = k.openFiles := by
  obtain ⟨_,_,t,start,count,perms,kind,found,_,rfl⟩ := growStack?_eq_some grown
  have same : (StackGrowth.grow k t.space start count perms kind).task? tid = k.task? tid := by
    unfold StackGrowth.grow
    split <;> rfl
  refine ⟨fun t' ht => ⟨t, found, ?_⟩, fun id => ?_, ?_⟩
  · simp only [task?_modifyTask, ite_true] at ht
    rw [same, found] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    rw [← ht]
  · show (StackGrowth.grow k t.space start count perms kind).fileTable? id = _
    unfold StackGrowth.grow
    split <;> rfl
  · show (StackGrowth.grow k t.space start count perms kind).openFiles = _
    unfold StackGrowth.grow
    split <;> rfl

theorem OpenAgree.grown {tid} {j s u v : KernelData} {trap fails} (h : OpenAgree tid j s)
    (jg : Attempt.growStack? j tid trap fails = some u) (sg : Attempt.growStack? s tid trap fails = some v) :
    OpenAgree tid u v := by
  obtain ⟨jt, jtab, jo⟩ := grown_frame jg
  obtain ⟨st, stab, so⟩ := grown_frame sg
  exact h.transport jt st jtab stab (by rw [jo]; exact same_files) (by rw [so]; exact same_files)

/-! ## `LiveFiles` with agreeing descriptions -/

def LiveOpen (tid : Tid) (file : FileId) (j s : KernelData) : Prop :=
  LiveFiles tid file j s ∧ OpenAgree tid j s

private theorem with_file {tid file left right j s} (h : ChildExternal tid left right (LiveOpen tid file) j s) :
    ChildExternal tid left right (fun a b => RepairResources tid a b ∧ TrackedFile tid file a b) j s :=
  { h with extra := ⟨h.extra.1.repair, h.extra.1.inode⟩ }

theorem liveOpen_live {tid file left right j s} (h : ChildExternal tid left right (LiveOpen tid file) j s) :
    ChildExternal tid left right (LiveFiles tid file) j s := { h with extra := h.extra.1 }

theorem liveOpen_hooks (tid : Tid) (file : FileId) (left right : PipeId) (tsc : BitVec 64) (present : Bool) :
    ProfileStepHooks P tsc present (ChildExternal tid left right (LiveOpen tid file)) := by
  apply profileStepHooks_child
  · intro j s address value h
    have kept := trackedFile_write address value (with_file h)
    have keep {k : KernelData} (old : ChildFdRows tid k) : ChildFdRows tid (X86.Machine.PhysicalMemory.write k address value) := by
      change ChildFdRows tid (Machine.Platform.writeByte k address.toNat value)
      rw [Memory.writeByte_eq k address.toNat value]
      exact old
    exact ⟨⟨kept.1, kept.2, keep h.extra.1.jointFds, keep h.extra.1.soloFds⟩, h.extra.2.write address value⟩
  · intro j s jt st trap h jl sl jp sp
    have kept := trackedFile_trap trap (with_file h) jl sl jp sp
    exact ⟨⟨kept.1, kept.2, h.extra.1.jointFds.withPhase jl _, h.extra.1.soloFds.withPhase sl _⟩,
      h.extra.2.setTask jl sl _ _ rfl rfl⟩

theorem liveOpen_repairs (tid : Tid) (file : FileId) (left right : PipeId) (reads writes : Flags) :
    ProfileRepairs tid left right reads writes (LiveOpen tid file) := by
  apply profileRepairs_of_resources (fun h => h.extra.1.repair)
  intro j s u v trap fails h jl sl
  have repair : ChildExternal tid left right (RepairResources tid) j s := { h with extra := h.extra.1.repair }
  exact ⟨⟨RepairResources.after_growth repair jl sl, TrackedFile.after_growth (with_file h) jl sl,
    h.extra.1.jointFds.grown jl, h.extra.1.soloFds.grown sl⟩, h.extra.2.grown jl sl⟩

theorem liveOpen_phase (tid : Tid) (file : FileId) (left right : PipeId) :
    PhaseFrame tid left right (LiveOpen tid file) := by
  intro j s jt st h jl sl p
  have e := liveFile_phase tid file left right (liveOpen_live h) jl sl p
  exact { e with extra := ⟨e.extra, h.extra.2.setTask jl sl _ _ rfl rfl⟩ }

end ProvableZdr.Gate.FrameProofs
