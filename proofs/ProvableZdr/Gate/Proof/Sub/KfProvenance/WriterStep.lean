import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipe
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveOpen
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeAlloc

/-! # Provenance of writable pipe descriptions across a kernel step -/

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open KernelFrame HandlerWalks

/-- Each writable description on this pipe already existed with the same open-file identity. -/
def WritersFrom (base : KernelData) (pipe : PipeId) (k : KernelData) : Prop :=
  ∀ id, WriterOn k pipe id → WriterOn base pipe id

namespace WritersFrom
variable {base k u : KernelData} {pipe : PipeId}

theorem refl (k : KernelData) (p : PipeId) : WritersFrom k p k := fun _ w => w

theorem of_rows (old : WritersFrom base pipe k)
    (rows : ∀ id f, u.openFiles.openFiles.get? id = some f → ∃ g, k.openFiles.openFiles.get? id = some g ∧
      f.status = g.status ∧ TargetKept g.target f.target) : WritersFrom base pipe u := by
  rintro id ⟨f,hit,target,write⟩
  obtain ⟨g,found,status,kind⟩ := rows id f hit
  apply old id
  refine ⟨g,found,?_,by simpa only [OpenFile.Writable,OpenFile.hasFlag,status] using write⟩
  rw [target] at kind
  rcases kind with eq | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
  · exact eq.symm
  all_goals cases bad

theorem of_kept (old : WritersFrom base pipe k) (keep : FilesKept k u) : WritersFrom base pipe u :=
  old.of_rows keep.opened

theorem of_files (old : WritersFrom base pipe k)
    (same : u.openFiles.openFiles = k.openFiles.openFiles) : WritersFrom base pipe u := by
  rintro id ⟨f,hit,kind,write⟩
  exact old id ⟨f,same ▸ hit,kind,write⟩

theorem install (old : WritersFrom base pipe k) (tb fd) (f : OpenFile) (flag)
    (other : ¬(f.target = .pipe pipe ∧ f.Writable)) : WritersFrom base pipe (k.installOpenFile tb fd f flag) :=
  fun id w => old id (install_writer_back other w).1

end WritersFrom

private theorem open_choice {base k : KernelData} {pipe rs req} (old : WritersFrom base pipe k)
    (c : Open.Choice k rs req) : WritersFrom base pipe (Open.effect k rs req c).kernel := by
  cases c with
  | failed err why =>
    cases why
    all_goals first
      | exact old
      | exact old.of_files rfl
      | (rename_i st; cases st <;> first | exact old | exact old.of_files (Live.truncateFileContents_tables _ _ _).2)
  | openedExisting fd path copied file md lookup checked target next opened =>
    obtain rfl := CatalogFrames.openTarget_kernel opened
    have plain := Live.openTarget_plain opened pipe
    apply WritersFrom.install _ _ _ _ _ (fun h => plain h.1)
    change WritersFrom base pipe (if _ then _ else _ : KernelData)
    split
    · exact old.of_files (Live.truncateFile_tables _ _ _ _).2
    · exact old
  | created =>
    refine WritersFrom.install ?_ _ _ _ _ ?_
    · exact old.of_files rfl
    · rintro ⟨bad,_⟩
      cases bad

private theorem open_run {base k raw a cpu r pipe} (old : WritersFrom base pipe k)
    (ran : Syscalls.execute k 2 raw a cpu = .ok r) : WritersFrom base pipe r.kernel := by
  refine (Walk.dispatch_keeps (Φ := WritersFrom base pipe) (post := fun _ => True)
    (handler := Handler.returning fun a => growingStacks (Open.execute (.decode a)))
    rfl (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  apply Installs.retry_fields (P := WritersFrom base pipe) (Q := WritersFrom base pipe)
    (fun k sp a n p kind prev => prev.of_kept (Quiet.grow k sp a n p kind).files) _ old inner
  intro c l v prev run
  obtain ⟨rs,ch,_,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) run
  rw [actual]
  exact open_choice prev ch

private theorem socket_run {base k raw a cpu r pipe} (old : WritersFrom base pipe k)
    (ran : Syscalls.execute k 41 raw a cpu = .ok r) : WritersFrom base pipe r.kernel := by
  refine (Walk.dispatch_keeps (Φ := WritersFrom base pipe) (post := fun _ => True)
    (handler := Handler.returning fun raw => Socket.Create.execute (.decode raw))
    rfl (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  rcases Installs.socket_run_at _ inner with steady | ⟨mid,t,tab,limit,fd,id,st,socks,steady,_,_,_,placed⟩
  · exact old.of_kept steady.handled.replied.files
  · rw [placed]
    have prev : WritersFrom base pipe {mid with sockets := socks} := old.of_kept steady.handled.replied.files
    exact prev.install _ _ _ _ (fun h => nomatch h.1)

private theorem dup_run {base s raw a cpu r pipe} (mi : MachineInv s) (old : WritersFrom base pipe s.external)
    (ran : Syscalls.execute s.external 33 raw a cpu = .ok r) : WritersFrom base pipe r.kernel := by
  refine (Walk.dispatch_keeps (Φ := WritersFrom base pipe) (post := fun _ => True)
    (handler := Handler.returning fun a => Dup2.execute (.decode a)) rfl
    (fun _ _ h prev => prev.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  rcases Installs.dup2_run _ inner with same | ⟨table,t,d,_,_,_,action⟩
  · exact same ▸ old
  rcases action with same | ⟨id,es,released⟩
  · rw [same]; exact old
  · exact old.of_kept (Quiet.releaseChecked (k := s.external.modifyFileTable _ _) mi.sockets released).files

private theorem fork_files {k u : KernelData} (frame : ForkRows.Frame k u) :
    u.openFiles.openFiles = k.openFiles.openFiles := by
  cases frame with
  | unchanged => rfl
  | allocated _ _ _ resources _ => exact congrArg OpenFileTable.openFiles resources.2.1

private theorem reply_without_pipe {s answers u es p} (mi : MachineInv s)
    (noPipe : ∀ {tid}, ∀ c : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some c → Engine.syscallNumber c.entry.context ≠ 293)
    (step : Engine.step P s (.reply answers) = .next u es) : WritersFrom s.external p u.external := by
  have old := WritersFrom.refl s.external p
  cases KernelFrame.reply mi step with
  | syscall c r pending ran done_ allowed kept ready noRestore init common fork _ _ _ _ _ _ _ exec group after_ =>
    apply WritersFrom.of_kept _ after_.child.files
    rcases child_reply_census_split _ allowed with usual | field | special
    · exact old.of_kept (common usual).replied.files
    · simp only [fieldReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at field
      rcases field with d | sk | ar | pp
      · exact dup_run mi old ((show Engine.syscallNumber c.entry.context = 33 from BitVec.eq_of_toNat_eq d) ▸ ran)
      · exact socket_run old ((show Engine.syscallNumber c.entry.context = 41 from BitVec.eq_of_toNat_eq sk) ▸ ran)
      · obtain ⟨_,h | h⟩ := Procs.arch_result mi c (BitVec.eq_of_toNat_eq ar) ran
        all_goals rw [h]; exact old
      · exact (noPipe c pending (BitVec.eq_of_toNat_eq pp)).elim
    · simp only [openReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with op | fk | ex | gr
      · exact open_run old ((show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq op) ▸ ran)
      · exact old.of_files (fork_files (fork (BitVec.eq_of_toNat_eq fk)))
      · exact old.of_kept (exec (BitVec.eq_of_toNat_eq ex))
      · exact old.of_kept (group (BitVec.eq_of_toNat_eq gr)).files
  | exit _ _ _ _ _ _ stage _ _ _ _ _ after_ => exact (old.of_kept stage.files).of_kept after_.child.files
  | start _ _ _ _ _ _ _ _ _ _ _ _ rows => exact old.of_files (congrArg OpenFileTable.openFiles rows.opened)

/-- Outside a pipe2 reply, every writer was already present under the same identity. -/
theorem writers_from_without_pipe {s d u es p} (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (noPipe : ∀ a, d = .reply a → ∀ {tid}, ∀ c : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some c →
      Engine.syscallNumber c.entry.context ≠ 293) : WritersFrom s.external p u.external := by
  have old := WritersFrom.refl s.external p
  cases d with
  | reply answers => exact reply_without_pipe mi (noPipe answers rfl) step
  | run i => exact old.of_files (congrArg OpenFileTable.openFiles (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step).files)
  | schedule pick => exact old.of_files (congrArg OpenFileTable.openFiles (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).files)
  | resume tid answers => exact old.of_kept (KernelFrame.resume mi step).files
  | network id ev =>
    obtain ⟨_,_,_,_,_,rows⟩ := network_child_tables step
    apply old.of_rows
    intro i f hit
    obtain ⟨g,was,st,changed | eq⟩ := rows i f hit
    · exact ⟨g,was,st,.inr (.inl changed)⟩
    · exact ⟨g,was,st,.inl eq⟩
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted mi step).elim

private theorem pair_other (k : KernelData) (tb : FileTableId) (rd wr : Nat) (b : BackingStore)
    {p : PipeId} (other : p ≠ k.freshPipe) : WritersFrom k p (installPair k tb rd wr b) := by
  let copied := {k with backing := b}
  let readEnd : OpenFile := ⟨.pipe k.freshPipe,0,OpenFlags.O_RDONLY⟩
  let writeEnd : OpenFile := ⟨.pipe k.freshPipe,0,OpenFlags.O_WRONLY⟩
  have base : WritersFrom k p copied := WritersFrom.refl k p
  have off : OpenTarget.pipe k.freshPipe ≠ .pipe p := fun eq => other (OpenTarget.pipe.inj eq).symm
  exact (base.install tb rd readEnd true (fun h => off h.1)).install tb wr writeEnd true (fun h => off h.1)

/-- A newly appearing writable description forces a PID-1 pipe2 reply. The
new pipe has exactly one writer and only one descriptor slot can hold it. -/
theorem writers_from_or_new_pipe {h s w d u es p} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (allowed : ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c) :
    WritersFrom s.external p u.external ∨
      ∃ a, ∃ (ref : KernelData.PendingSyscall s.external pid1) (which : Launch.Pipe2Which),
        d = .reply a ∧ s.external.pendingSyscall? pid1 = some ref ∧ Engine.syscallNumber ref.entry.context = 293 ∧
        Launch.PendingPipe2 which.fildes which.retPC s ∧ which.priorMon h s ∧
        p = s.external.freshPipe ∧ SoleWriter u.external p := by
  by_cases pipe : ∃ a tid, ∃ (ref : KernelData.PendingSyscall s.external tid), d = .reply a ∧
      s.external.pendingSyscall? tid = some ref ∧ Engine.syscallNumber ref.entry.context = 293
  · obtain ⟨a,tid,ref,rfl,pend,num⟩ := pipe
    have obs : ∃ c, (Edge.mk s (.reply a) u es).call = some c ∧ c.tid = tid ∧ c.nr = 293 := by
      simp [Edge.call,ref.selected,pend,num]
    obtain ⟨c,seen,actor,nr⟩ := obs
    have pid : tid = pid1 := by
      apply Classical.byContradiction
      intro other
      have row := (allowed c seen).1
      simp only [ite_eq_right (fun eq => other (actor.symm.trans eq))] at row
      split at row <;> rw [nr] at row <;> exact absurd row (by decide +kernel)
    cases pid
    obtain ⟨_,which,_,prepared,prior⟩ := Pid1FdSources.PipeSlots.pending_allocation inv src ref num
    rcases pipe_kernel inv src.machine which prepared step with kept | ⟨tb,rd,wr,b,t,after⟩
    · exact .inl (fun _ => kept.writer)
    · by_cases same : p = s.external.freshPipe
      · have noOld : ∀ id f, s.external.openFiles.openFiles.get? id = some f → f.target ≠ .pipe s.external.freshPipe := by
          intro id f hit tg
          have live := Extra.OpenPipe.of_source inv src hit tg
          rw [fresh_pipe_absent] at live
          cases live
        have sole := pair_sole s.external tb rd wr b p noOld (fun bad => (bad same).elim)
        exact .inr ⟨a,ref,which,rfl,pend,num,prepared,prior,same,after ▸
          (SoleWriter.of_kept (k := installPair s.external tb rd wr b) (Kept.of_eq rfl rfl) sole)⟩
      · exact .inl (after ▸ (pair_other s.external tb rd wr b same))
  · exact .inl (writers_from_without_pipe src.machine step (fun a dec tid c pend nr => pipe ⟨a,tid,c,dec,pend,nr⟩))

end ProvableZdr.Gate.Proof.Sub.KfProvenance
