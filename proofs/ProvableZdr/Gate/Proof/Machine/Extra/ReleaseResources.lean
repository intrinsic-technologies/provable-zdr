import ProvableZdr.Gate.Proof.Machine.Extra.SocketOwnership
import ProvableZdr.Gate.Proof.Files.SocketRelease

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM

private def Erased (k u : KernelData) (file : OpenFileId) : Prop :=
  ∀ id, u.openFiles.openFiles.get? id = if file = id then none else k.openFiles.openFiles.get? id

private theorem no_epolls {k : KernelData} (usable : usableFiles k)
    {id f} (row : k.openFiles.openFiles.get? id = some f) (ep : Epoll.State) : f.target ≠ .epoll ep := by
  have held := usable _ _ row
  intro target
  rw [target] at held
  exact held

private theorem epoll_lookup (table : OpenFileTable) (edit : Epoll.State → Epoll.State)
    (clean : ∀ id f, table.openFiles.get? id = some f → ∀ ep, f.target ≠ .epoll ep) (id : OpenFileId) :
    (table.mapEpolls edit).openFiles.get? id = table.openFiles.get? id := by
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases row : table.openFiles[id]? with
  | none => rfl
  | some opened =>
    have excluded := clean id opened row
    cases shape : opened.target <;> simp [shape,OpenTarget.testEpoll] <;> exact (excluded _ shape).elim

private theorem erased_rows {k : KernelData} (usable : usableFiles k) (file : OpenFileId) :
    Erased k {k with openFiles := k.openFiles.erase file} file := by
  intro id
  let table := {k.openFiles with openFiles := k.openFiles.openFiles.erase file}
  have raw (key : OpenFileId) : table.openFiles.get? key =
      if file = key then none else k.openFiles.openFiles.get? key := by
    simp [table,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
  have clean (key f) (row : table.openFiles.get? key = some f) (ep : Epoll.State) : f.target ≠ .epoll ep := by
    rw [raw] at row
    split at row <;> first | contradiction | exact no_epolls usable row ep
  exact (epoll_lookup table _ clean id).trans (raw id)

private theorem Erased.clean {k u file} (h : Erased k u file) (usable : usableFiles k)
    {id f} (row : u.openFiles.openFiles.get? id = some f) (ep : Epoll.State) : f.target ≠ .epoll ep := by
  rw [h] at row
  split at row <;> first | contradiction | exact no_epolls usable row ep

private theorem Erased.wake {k u file} (h : Erased k u file) (usable : usableFiles k) (pipe : PipeId) :
    Erased k ((u.notifyPipeReaders pipe Epoll.anyEvents).notifyPipeWriters pipe Epoll.anyEvents) file := by
  let a := u.notifyPipeReaders pipe Epoll.anyEvents
  have one (id) : a.openFiles.openFiles.get? id = u.openFiles.openFiles.get? id :=
    epoll_lookup u.openFiles _ (fun _ _ hit ep => h.clean usable hit ep) id
  intro id
  have two : (a.notifyPipeWriters pipe Epoll.anyEvents).openFiles.openFiles.get? id = a.openFiles.openFiles.get? id :=
    epoll_lookup a.openFiles _ (fun key _ hit ep => h.clean usable ((one key).symm.trans hit) ep) id
  exact (two.trans (one id)).trans (h id)

private theorem prepare {k : KernelData} (usable : usableFiles k) (clean : NoKvm k) (file : OpenFileId) :
    ∃ raw : KernelData, releasedFileResources k file = raw.dropUnopenedPipes ∧
      Erased k raw file ∧ raw.sockets = k.sockets ∧ raw.pipes = k.pipes := by
  simp only [releasedFileResources,releaseDriver_noKvm clean file]
  have gone := erased_rows usable file
  repeat' split
  all_goals first
    | exact ⟨_,rfl,gone,rfl,rfl⟩
    | exact ⟨_,rfl,gone.wake usable _,rfl,rfl⟩

private theorem keep_pipe {k : KernelData} {id f pipe} (row : k.openFiles.openFiles.get? id = some f)
    (target : f.target = .pipe pipe) (live : (k.pipe? pipe).isSome = true) :
    (k.dropUnopenedPipes.pipe? pipe).isSome = true := by
  obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp live
  have referenced : k.openFiles.openFiles.toList.any (fun row => match row.2.target.testPipe with
      | .is other => other == pipe | .isNot | .unknown => false) = true :=
    List.any_eq_true.mpr ⟨(id,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,
      by simp [target,OpenTarget.testPipe]⟩
  simp only [KernelData.dropUnopenedPipes,KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_filter',show k.pipes[pipe]? = some p from hit,Option.filter_some]
  split
  · rfl
  · rename_i missing
    -- lean-x86: a pipe is also kept while it has external readers.
    exact (missing (by
      first
        | exact Bool.or_eq_true_iff.mpr (.inr referenced)
        | (rw [Bool.or_eq_true]; exact .inr referenced)
        | simp [referenced])).elim

/-- Erasing one open description preserves all pipe rows still referenced by
another description, and leaves the socket table available for endpoint release. -/
private theorem resource_rows {k : KernelData} (usable : usableFiles k) (clean : NoKvm k) (file : OpenFileId) :
    let u := releasedFileResources k file
    Erased k u file ∧ usableFiles u ∧ u.sockets = k.sockets := by
  obtain ⟨raw,eq,erased,sockets,pipes⟩ := prepare usable clean file
  dsimp only
  rw [eq]
  refine ⟨erased,?_,sockets⟩
  intro id f row
  have hit : raw.openFiles.openFiles.get? id = some f := row
  have prior : k.openFiles.openFiles.get? id = some f := by
    rw [erased] at hit; split at hit <;> first | contradiction | exact hit
  have was := usable _ _ prior
  cases target : f.target <;> rw [target] at was
  all_goals first
    | exact keep_pipe hit target (by simpa only [KernelData.pipe?,pipes] using was)
    | exact was
    | simpa only [KernelData.socket?,KernelData.dropUnopenedPipes,sockets] using was

/-- Conditions used by each final-release iteration. -/
structure ReleaseTables (k : KernelData) : Prop where
  files : usableFiles k
  ownership : SocketOwnership k
  bound : SocketIdsBelowNext k
  protocols : OnlyVsockSockets k
  noKvm : NoKvm k

theorem ReleaseTables.frame {k u : KernelData} (t : ReleaseTables k) (files : u.openFiles = k.openFiles)
    (pipes : u.pipes = k.pipes) (socks : u.sockets = k.sockets) (vms : u.drivers.kvm = k.drivers.kvm) :
    ReleaseTables u := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,socks] using t.files
  · simpa only [SocketOwnership,KernelData.socket?,files,socks] using t.ownership
  · simpa only [SocketIdsBelowNext,KernelData.socket?,socks] using t.bound
  · simpa only [OnlyVsockSockets,KernelData.socket?,socks] using t.protocols
  · rw [files]; exact t.noKvm.files
  · rw [vms]; exact t.noKvm.vms

private theorem Erased.prior {k u file} (rows : Erased k u file) {id opened}
    (row : u.openFiles.openFiles.get? id = some opened) :
    file ≠ id ∧ k.openFiles.openFiles.get? id = some opened := by
  rw [rows] at row
  split at row <;> first | contradiction | exact ⟨by assumption,row⟩

private theorem erase_socket_files {k mid : KernelData} {fd sid file sock}
    (tables : ReleaseTables k) (rows : Erased k mid fd) (usable : usableFiles mid)
    (found : k.openFiles.openFiles.get? fd = some file) (target : file.target = .socket sid)
    (socket : k.socket? sid = some sock) :
    usableFiles {mid with sockets.sockets := mid.sockets.sockets.erase sid} := by
  intro id opened hit
  have held := usable id opened hit
  cases shape : opened.target <;> rw [shape] at held
  case socket other =>
    obtain ⟨different,prior⟩ := rows.prior hit
    have distinct : sid ≠ other := by
      intro eq
      subst other
      exact different (tables.ownership sid sock fd id file opened socket found prior target shape)
    change ((mid.sockets.sockets.erase sid)[other]?).isSome = true
    change (mid.sockets.sockets[other]?).isSome = true at held
    simpa [Std.TreeMap.getElem?_erase,distinct] using held
  all_goals exact held

/-- A checked final release succeeds for every open-file kind seen at the gate.
A surviving description keeps its pipe or socket; a held description stays in the table.
(lean-x86: releasing a socket description erases its socket row, so the frame is
`LinuxLemmas.Close`'s `ReleaseOpenKept`, which is `VM.ReleaseKept` without the `sockets` field.) -/
theorem release_open_frame {k : KernelData} (tables : ReleaseTables k) (fd : OpenFileId) :
    ∃ u events, k.releaseOpenFileCheckedE fd = .ok (u,events) ∧ ReleaseTables u ∧
      KernelData.ReleaseOpenKept k u ∧ u.nextPidIdentity = k.nextPidIdentity ∧ u.hostFacts = k.hostFacts ∧
      ∀ id, k.openFileHeld id = true →
        u.openFiles.openFiles.get? id = k.openFiles.openFiles.get? id := by
  have gap : k.pipeReleaseGap? fd = none := by
    unfold KernelData.pipeReleaseGap?
    rw [transfer_unwatched tables.files fd]
    repeat' split
    all_goals first | rfl | contradiction | (simp at *; done) | simp_all
  have released : k.releaseOpenFileCheckedE fd =
      .ok (k.releaseOpenFile fd, KernelData.releaseOutputs k (k.releaseOpenFile fd)) := by
    rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl
  have survivors := Files.release_file_survivors k fd
  refine ⟨_, _, released, ?_⟩
  cases held : k.openFileHeld fd with
  | true =>
    have same : k.releaseOpenFile fd = k := by
      rw [KernelData.releaseOpenFile_eq, if_pos held]
    rw [same]
    exact ⟨tables,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,tables.noKvm⟩,rfl,rfl,fun _ _ => rfl⟩
  | false =>
    let mid := releasedFileResources k fd
    have stable : mid.nextPidIdentity = k.nextPidIdentity ∧ mid.hostFacts = k.hostFacts := by
      simp only [mid,releasedFileResources,releaseDriver_noKvm tables.noKvm fd]
      repeat' first | exact ⟨rfl,rfl⟩ | split
    obtain ⟨erased,usable,same⟩ := resource_rows tables.files tables.noKvm fd
    have kept := releasedFileResources_kept tables.noKvm fd
    have ownership : SocketOwnership mid :=
      tables.ownership.of_rows tables.files (fun _ _ hit => (erased.prior hit).2)
    have midBound : SocketIdsBelowNext mid := by
      simpa only [SocketIdsBelowNext,KernelData.socket?,show mid.sockets = k.sockets from same] using tables.bound
    have retained (id) (live : k.openFileHeld id = true) :
        mid.openFiles.openFiles.get? id = k.openFiles.openFiles.get? id := by
      have ne : fd ≠ id := fun eq => Bool.noConfusion (held.symm.trans (eq ▸ live))
      exact (erased id).trans (ite_eq_right ne)
    by_cases isSocket : ∃ opened sid, k.openFiles.openFiles.get? fd = some opened ∧ opened.target = .socket sid
    · obtain ⟨opened,sid,row,target⟩ := isSocket
      have alive := tables.files fd opened row
      rw [target] at alive
      obtain ⟨sock,socket⟩ := Option.isSome_iff_exists.mp alive
      let u := {mid with sockets.sockets := mid.sockets.sockets.erase sid}
      have eqU : k.releaseOpenFile fd = u := by
        rw [KernelData.releaseOpenFile_eq, if_neg (by simp [held])]
        simp only [row, Option.map_some, target, OpenTarget.testSocket]
        all_goals rfl
      rw [eqU] at survivors ⊢
      have kept' : KernelData.ReleaseOpenKept k u :=
        ⟨kept.current,kept.tasks,kept.spaces,kept.backing,kept.processes,kept.fileSystem,kept.ttys,
          ⟨kept.noKvm.files,kept.noKvm.vms⟩⟩
      have bound : SocketIdsBelowNext u := by
        intro sid old atSocket
        have prior := survivors sid old atSocket
        change sid < mid.sockets.nextSocket
        rw [show mid.sockets = k.sockets from same]
        exact tables.bound sid old prior
      exact ⟨⟨erase_socket_files tables erased usable row target socket,
        tables.ownership.of_rows tables.files (fun _ _ hit => (erased.prior hit).2),bound,
        survivors.protocols tables.protocols,
        kept'.noKvm⟩,kept',stable.1,stable.2,retained⟩
    · have eqU : k.releaseOpenFile fd = mid := by
        rw [KernelData.releaseOpenFile_eq, if_neg (by simp [held])]
        cases row : k.openFiles.openFiles.get? fd with
        | none => rfl
        | some opened =>
          cases target : opened.target <;> simp only [Option.map_some,target,OpenTarget.testSocket] <;>
            first | rfl | exact (isSocket ⟨_,_,row,target⟩).elim
      rw [eqU] at survivors ⊢
      exact ⟨⟨usable,ownership,midBound,survivors.protocols tables.protocols,
        kept.noKvm⟩,⟨kept.current,kept.tasks,kept.spaces,kept.backing,kept.processes,kept.fileSystem,
        kept.ttys,kept.noKvm⟩,stable.1,stable.2,retained⟩

theorem release_open_tables {k : KernelData} (tables : ReleaseTables k) (fd : OpenFileId) :
    ∃ u events, k.releaseOpenFileCheckedE fd = .ok (u,events) ∧ ReleaseTables u ∧
      KernelData.ReleaseOpenKept k u ∧ ∀ id, k.openFileHeld id = true →
        u.openFiles.openFiles.get? id = k.openFiles.openFiles.get? id := by
  obtain ⟨u,events,ran,after,kept,_,_,held⟩ := release_open_frame tables fd
  exact ⟨u,events,ran,after,kept,held⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
