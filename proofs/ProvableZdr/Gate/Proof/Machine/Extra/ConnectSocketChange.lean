import ProvableZdr.Gate.Proof.Machine.Extra.Network
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- What a returning connect retry may edit on the endpoint: never to a new failure, never out of
`.connected`. -/
structure ConnectSocketChange (old tab : SocketTable) (id : SocketId) (a b : LinuxUser.Socket) : Prop where
  before : old.socket? id = some a
  after : tab.socket? id = some b
  next : tab.nextSocket = old.nextSocket
  other : ∀ i, i ≠ id → tab.socket? i = old.socket? i
  failed : ∀ peer err, b.vsockState? = some (.failed peer err) → a.vsockState? = some (.failed peer err)
  connected : (a.vsockState?.any (· matches .connected ..)) = true →
    (b.vsockState?.any (· matches .connected ..)) = true

theorem ConnectSocketChange.refl {t : SocketTable} {id a} (row : t.socket? id = some a) :
    ConnectSocketChange t t id a a :=
  ⟨row,row,rfl,fun _ _ => rfl,fun _ _ h => h,fun h => h⟩

theorem ConnectSocketChange.modify {t tab : SocketTable} {sid a b} (h : ConnectSocketChange t tab sid a b)
    (f : LinuxUser.Socket → LinuxUser.Socket)
    (failed : ∀ peer err, (f b).vsockState? = some (.failed peer err) → b.vsockState? = some (.failed peer err))
    (connected : b.vsockState?.any (· matches .connected ..) = true →
      (f b).vsockState?.any (· matches .connected ..) = true) : ConnectSocketChange t (tab.modify sid f) sid a (f b) := by
  refine ⟨h.before,?_,h.next,?_,fun p e q => h.failed p e (failed p e q),fun q => connected (h.connected q)⟩
  · have atId := h.after
    simp only [SocketTable.socket?,Std.TreeMap.get?_eq_getElem?] at atId
    simp [SocketTable.modify,SocketTable.socket?,atId]
  · intro i ne
    rw [← h.other i ne]
    simp [SocketTable.modify,SocketTable.socket?,Std.TreeMap.getElem?_modify,Ne.symm ne]

namespace ConnectSocketChange
variable {k : KernelData} {tab : SocketTable} {id : SocketId} {a b : LinuxUser.Socket}

private theorem wait_read (h : ConnectSocketChange k.sockets tab id a b) (file : OpenFileId) :
    tab.waitSocket? k.openFiles file =
      (do
        let opened ← k.openFiles.openFiles.get? file
        guard (!opened.hasFlag Files.OpenFlags.O_PATH)
        let .socket sid := opened.target | none
        if sid = id then some b else k.socket? sid) := by
  unfold SocketTable.waitSocket?
  cases hit : k.openFiles.openFiles.get? file with
  | none => rfl
  | some t =>
    by_cases path : t.hasFlag Files.OpenFlags.O_PATH = true
    · simp [path,guard,failure,Alternative.failure]
    · cases target : t.target <;> simp [path,target,guard] <;>
        first | rfl | (split <;> first | exact h.other _ (by assumption) | (subst_vars; exact h.after))

private theorem other_file (h : ConnectSocketChange k.sockets tab id a b)
    (own : SocketOwnership k) {file opened fd} (found : k.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .socket id) (ne : fd ≠ file) :
    tab.waitSocket? k.openFiles fd = k.sockets.waitSocket? k.openFiles fd := by
  rw [h.wait_read]
  unfold SocketTable.waitSocket?
  cases fileAt : k.openFiles.openFiles.get? fd with
  | none => rfl
  | some f =>
    by_cases path : f.hasFlag Files.OpenFlags.O_PATH = true
    · simp [path,guard,failure,Alternative.failure]
    · cases ft : f.target <;> simp [path,ft,guard]
      rename_i sid
      have diff : sid ≠ id := fun eq => ne (own id a fd file f opened h.before fileAt found (eq ▸ ft) target)
      simp [diff,KernelData.socket?]

private theorem for_data (h : ConnectSocketChange k.sockets tab id a b) (fd : OpenFileId)
    (holds : (k.sockets.waitSocket? k.openFiles fd).any (fun t => t.vsockState?.any (· matches .connected ..)) = true) :
    (tab.waitSocket? k.openFiles fd).any (fun t => t.vsockState?.any (· matches .connected ..)) = true := by
  rw [h.wait_read]
  unfold SocketTable.waitSocket? at holds
  cases fileAt : k.openFiles.openFiles.get? fd with
  | none => rw [fileAt] at holds; cases holds
  | some f =>
    rw [fileAt] at holds
    by_cases path : f.hasFlag Files.OpenFlags.O_PATH = true
    · simp [path,guard,failure,Alternative.failure] at holds
    · cases ft : f.target <;> simp [path,ft,guard,failure,Alternative.failure] at holds ⊢
      rename_i sid
      by_cases same : sid = id
      · subst sid
        simpa using h.connected (by simpa [h.before] using holds)
      · simpa [same,KernelData.socket?] using holds

/-- Once the returning caller has dropped its connect wait, changing its
endpoint preserves all remaining socket waits and error latches. -/
theorem stop {hist s file opened tab id a b} (prior : KernelStop hist s) (only : OnlyVsockSockets s.external)
    (edit : ConnectSocketChange s.external.sockets tab id a b)
    (fileAt : s.external.openFiles.openFiles.get? file = some opened) (target : opened.target = .socket id)
    (released : ∀ tid t, s.external.task? tid = some t → t.heldWait ≠ some (.socket (.vsock (.connect file)))) :
    KernelStop hist {s with external.sockets := tab} := by
  let k := s.external
  have present (i : SocketId) : (tab.socket? i).isSome = (k.socket? i).isSome := by
    by_cases eq : i = id
    · subst i; exact (congrArg Option.isSome edit.after).trans (congrArg Option.isSome edit.before).symm
    · exact congrArg Option.isSome (edit.other i eq)
  have waits : ({k with sockets := tab} : KernelData).socketWaitsValid = true := by
    apply List.all_eq_true.mpr
    rintro ⟨tid,t⟩ mem
    have atTask : k.task? tid = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    have old := List.all_eq_true.mp prior.sockets.1 (tid,t) mem
    cases held : t.heldWait with
    | none => simp [held]
    | some wait =>
      cases wait <;> simp only [held] at old ⊢ <;> try rfl
      case socket w =>
        obtain ⟨v,rfl⟩ := wait_vsock only old
        cases v with
        | connect fd =>
          have ne : fd ≠ file := fun eq => released tid t atTask (eq ▸ held)
          simpa only [SocketTable.socketWaitValid,k,edit.other_file prior.ownership.1 fileAt target ne] using old
        | send it | receive it =>
          simp only [SocketTable.socketWaitValid,Bool.and_eq_true] at old ⊢
          exact ⟨old.1,edit.for_data _ old.2⟩
  have errs : socketErrors ({k with sockets := tab} : KernelData) := by
    intro i sock hit
    by_cases eq : i = id
    · subst i
      obtain rfl := Option.some.inj (edit.after.symm.trans hit)
      intro peer e h
      exact prior.sockets.2 id a edit.before peer e (edit.failed peer e h)
    · exact prior.sockets.2 _ _ ((edit.other i eq).symm.trans hit)
  refine ⟨prior.debug,prior.issue,?_,⟨waits,errs⟩,prior.held,?_,prior.signals,prior.exitWork,
    ⟨prior.ownership.1.of_rows prior.files (fun _ _ hit => hit),?_⟩⟩
  · intro fd f found
    have ok := prior.files fd f found
    cases tag : f.target <;> simp only [tag] at ok <;> first | exact ok | exact (present _).trans ok
  · intro tid t e w row ph scope
    obtain ⟨args,_,child⟩ := prior.blocked tid t e w row ph scope
    exact ⟨waitArgs_of_space (s := s) rfl rfl args,trivial,child⟩
  · intro i sock found
    rw [show ({k with sockets := tab} : KernelData).sockets.nextSocket = k.sockets.nextSocket from edit.next]
    obtain ⟨old,hit⟩ := Option.isSome_iff_exists.mp ((present i) ▸ (Option.isSome_iff_exists.mpr ⟨sock,found⟩))
    exact prior.ownership.2 i old hit

end ConnectSocketChange
end ProvableZdr.Gate.Proof.Extra.KernelStop
