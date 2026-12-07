import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Open-description offsets can change independently while the description
targets and status flags used by pending waits retain their values. -/
def FileOffsets (a b : OpenFileTable) : Prop :=
  ∀ id, ∃ n, b.openFiles.get? id = (a.openFiles.get? id).map (fun f => {f with offset := n})

theorem FileOffsets.refl (a : OpenFileTable) : FileOffsets a a := by
  intro id
  cases hit : a.openFiles.get? id with
  | none => exact ⟨0,rfl⟩
  | some f => exact ⟨f.offset,rfl⟩

theorem FileOffsets.set {k : KernelData} {id f} (row : k.openFiles.openFiles.get? id = some f) (n : Nat) :
    FileOffsets k.openFiles (k.setOpenFileOffset id f n).openFiles := by
  intro key
  by_cases eq : id = key
  · subst key
    refine ⟨n,?_⟩
    simp [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?] at row ⊢
    rw [row]; rfl
  · obtain ⟨v,same⟩ := FileOffsets.refl k.openFiles key
    refine ⟨v,?_⟩
    simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,eq] using same

private theorem FileOffsets.socket {a b} (edits : FileOffsets a b) (tab : SocketTable) (key : OpenFileId) :
    tab.waitSocket? b key = tab.waitSocket? a key := by
  obtain ⟨n,row⟩ := edits key
  unfold SocketTable.waitSocket?
  rw [row]
  cases a.openFiles.get? key <;> rfl

private theorem FileOffsets.waitValid {a b} (edits : FileOffsets a b) (tab : SocketTable) (ident : Nat) (w : SocketWait) :
    tab.socketWaitValid b ident w = tab.socketWaitValid a ident w := by
  rcases w with ⟨_ | _ | _⟩ <;> simp only [SocketTable.socketWaitValid,edits.socket]

/-- A seek changes neither the liveness nor the flags of any held reference,
including the open descriptions checked by socket wait validation. -/
theorem stop_of_file_offsets {h s} (stop : KernelStop h s) (files : OpenFileTable)
    (edits : FileOffsets s.external.openFiles files) :
    KernelStop h {s with external.openFiles := files} := by
  let u : KernelState := {s with external.openFiles := files}
  change KernelStop h u
  have prior {id f} (row : files.openFiles.get? id = some f) :
      ∃ old, s.external.openFiles.openFiles.get? id = some old ∧ old.target = f.target ∧ old.status = f.status := by
    obtain ⟨n,changeAt⟩ := edits id
    rw [changeAt] at row
    obtain ⟨old,seen,eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    exact ⟨old,seen,rfl,rfl⟩
  refine ⟨stop.debug, stop.issue, ?_, ⟨?_,stop.sockets.2⟩, ?_, ?_, stop.signals, stop.exitWork, ⟨?_,stop.ownership.2⟩⟩
  · intro id f row
    obtain ⟨old,atOld,target,_⟩ := prior row
    have alive := stop.files id old atOld
    change (match f.target with | .pipe p => _ | .socket i => _ | .epoll _ => False | _ => True)
    rw [←target]
    exact alive
  · change s.external.tasks.toList.all _ = true
    apply Eq.trans _ stop.sockets.1
    apply List.all_congr rfl
    rintro ⟨id,t⟩
    cases held : t.heldWait with
    | none => simp only [held]
    | some wait => cases wait <;> simp only [held] <;> exact edits.waitValid _ _ _
  · intro tid t wait row held id mem
    obtain ⟨f,seen,blocking⟩ := stop.held tid t wait row held id mem
    obtain ⟨n,atNew⟩ := edits id
    exact ⟨{f with offset := n},by simpa only [seen,Option.map_some] using atNew,blocking⟩
  · intro tid t entry wait row blocked scope
    obtain ⟨args,reset,child,parent⟩ := stop.blocked tid t entry wait row blocked scope
    refine ⟨?_,?_,child,parent⟩
    · exact waitArgs_of_space (s := s) rfl rfl args
    · exact reset
  · intro sid sock f g x y live fx gy xt yt
    obtain ⟨old,first,tag,_⟩ := prior fx
    obtain ⟨other,second,tag',_⟩ := prior gy
    exact stop.ownership.1 sid sock f g old other live first second (tag.trans xt) (tag'.trans yt)

end ProvableZdr.Gate.Proof.Extra.KernelStop
