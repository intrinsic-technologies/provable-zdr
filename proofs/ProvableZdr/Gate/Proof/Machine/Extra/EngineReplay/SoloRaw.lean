import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloReturn
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Only the descriptors held by the engine can be visited by an inline group exit. -/
def SoloDescriptors (kind : OpenTarget → Prop) (tid : Tid) (k : KernelData) : Prop :=
  ∀ {t table fd slot f}, k.task? tid = some t → k.fileTable? t.fileTable = some table →
    table.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    kind f.target

abbrev SoloFileRows := SoloDescriptors (fun x => (∃ p, x = .pipe p) ∨ ∃ i, x = .file i)
abbrev SoloNonSocket := SoloDescriptors (fun x => ∀ n, x ≠ .socket n)

theorem SoloFileRows.nonSocket {tid k} (h : SoloFileRows tid k) : SoloNonSocket tid k := by
  intro t tab fd slot f row table desc hit n
  rcases h row table desc hit with ⟨p,a⟩ | ⟨i,a⟩ <;> simp [a]

theorem SoloFileRows.atPrefix {loaded tid ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloFileRows tid s.external := by
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  intro t table fd slot f row tab desc found
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,row,tab,desc,Option.bind_some,found]
  rcases opened _ _ seen with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h | h,_⟩
  all_goals first | exact .inl ⟨_,h⟩ | exact .inr ⟨_,h⟩

/-- On lean-x86 every socket is AF_VSOCK, so no table reaches a TCP socket
(`LinuxLemmas.TerminalFiles`). -/
theorem SoloNonSocket.terminal {tid k t} (files : SoloNonSocket tid k) (row : k.task? tid = some t) :
    VM.TerminalFilesQuiet k t.fileTable :=
  trivial

/-- Facts needed between the raw call and the signal scan of its return. -/
abbrev SoloRaw (tid : Tid) (k : KernelData) := SoloFacts tid k ∧ SoloNonSocket tid k

private theorem SoloDescriptors.quiet {kind tid k u} (h : SoloDescriptors kind tid k) (q : Quiet k u)
    (preserve : ∀ {a b}, kind a → TargetKept a b → kind b) : SoloDescriptors kind tid u := by
  intro t table fd slot f row tab desc found
  obtain ⟨old,before,_,kept⟩ := q.files.opened _ _ found
  apply preserve _ kept
  exact h (by simpa only [KernelData.task?,q.tasks] using row)
    (by simpa only [KernelData.fileTable?,q.tables] using tab) desc before

theorem SoloFileRows.quiet {tid k u} (h : SoloFileRows tid k) (q : Quiet k u) : SoloFileRows tid u := by
  apply SoloDescriptors.quiet (kind := fun x => (∃ p, x = .pipe p) ∨ ∃ i, x = .file i) (tid := tid) h q
  intro a b kind kept
  rcases kind with ⟨p,pipe⟩ | ⟨i,file⟩
  · exact .inl ⟨p,(kept.eq (by simp [PlainTarget,pipe])).trans pipe⟩
  · exact .inr ⟨i,(kept.eq (by simp [PlainTarget,file])).trans file⟩

theorem SoloRaw.quiet {tid k u} (h : SoloRaw tid k) (q : Quiet k u) : SoloRaw tid u := by
  have tasks (id) : u.task? id = k.task? id := by simp only [KernelData.task?,q.tasks]
  refine ⟨⟨h.1.1.frame (fun id => congrArg _ (tasks id)) q.processes,
    fun id t row => h.1.2.1 id t (tasks id ▸ row),
    fun id p row => h.1.2.2 id p (by simpa only [KernelData.process?,q.processes] using row)⟩,?_⟩
  apply SoloDescriptors.quiet (kind := fun x => ∀ n, x ≠ .socket n) (tid := tid) h.2 q
  intro a b plain kept n
  rcases kept with eq | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩
  · exact eq ▸ plain n
  all_goals simp [eq]

theorem SoloRaw.memory {tid k u} (h : SoloRaw tid k) (m : Procs.MemoryFrame k u) : SoloRaw tid u := by
  cases m
  exact ⟨⟨⟨h.1.1.owner,h.1.1.group⟩,h.1.2.1,h.1.2.2⟩,h.2⟩

theorem SoloRaw.setTask {tid k id t} (h : SoloRaw tid k) (row : k.task? id = some t)
    (v : Task) (proc : v.process = t.process) (mode : SoloMode v.phase) (table : v.fileTable = t.fileTable) :
    SoloRaw tid (k.setTask id v) := by
  refine ⟨h.1.set row v proc mode,?_⟩
  intro task tab fd slot opened found atTab desc hit
  rw [task?_setTask] at found
  split at found
  · subst id; cases found
    exact h.2 row (table ▸ atTab) desc hit
  · exact h.2 found atTab desc hit

theorem SoloRaw.changeTask {tid} (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) :
    Files.WriteActions.KernelKeeps (SoloRaw tid) (modifyCurrentTask f) := by
  intro ctx last v h actual
  obtain ⟨id,t,_,row,updated⟩ := run_modifyCurrentTask actual
  rw [updated]
  exact h.setTask row (f t) (proc t) (phase t ▸ h.1.2.1 id t row) (table t)

theorem SoloRaw.returning {tid k nr raw answers cpu result} {body : RawArguments → SysM (BitVec 64)}
    (h : SoloRaw tid k) (which : catalog.lookup nr = some (Handler.returning body))
    (keep : Files.WriteActions.KernelKeeps (SoloRaw tid) (body raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    SoloRaw tid result.kernel ∧ ∃ v, result.outcome = .returns v := by
  apply Walk.dispatch_rel (R := SoloRaw tid) (post := fun out => ∃ v, out = .returns v) which _ SoloRaw.quiet ran
  intro last out hit
  unfold Handler.returning at hit
  rw [StateT.run_map] at hit
  cases inner : (body raw).run {kernel := k, answers, cpu} with
  | error err => rw [inner] at hit; cases hit
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [inner] at hit
    cases hit
    exact ⟨keep h inner,v,rfl⟩

set_option maxHeartbeats 800000 in
/-- These calls only edit memory, an open-file offset, or clear-child-TID.
Their accepted returns pass through the ordinary signal scan. -/
theorem soloBasicReply {tid k nr raw ans cpu r} (h : SoloRaw tid k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) :
    SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Procs.Seek.body_preserves (fun h hit _ => h.quiet (Quiet.openFiles _ _ (FilesKept.insert hit rfl (.refl _)))) _) ran
  · exact h.returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (Procs.MmapCall.body_preserves SoloRaw.memory (fun h file => h.quiet (Handlers.syncFile _ file)) _) ran
  · exact h.returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (Procs.protect_body_preserves SoloRaw.memory _) ran
  · exact h.returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (Procs.unmap_body_preserves SoloRaw.memory _) ran
  · exact h.returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (Procs.break_body_preserves SoloRaw.memory _) ran
  · exact h.returning (body := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves _ (SoloRaw.changeTask (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay
