import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem rows {k u} (edit : PipeEdit k u) : IoRows k u := by
  induction edit with
  | refl | store | epolls => exact IoRows.same
  | block w on row phase => exact IoRows.selected on row rfl rfl rfl rfl (fun _ h => .inl h) (.inr ⟨_,w,phase,rfl⟩)
  | @queue k tid info on num =>
    refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_,rfl,rfl⟩
    intro caller t cur row
    obtain rfl := Option.some.inj (on.symm.trans cur)
    refine ⟨fun id ne => by simp [task?_modifyTask,Ne.symm ne],fun _ _ => rfl,
      {t with pendingSignals := t.pendingSignals ++ [info]},by simp [task?_modifyTask,row],
      rfl,rfl,rfl,rfl,?_,.inl rfl⟩
    intro i mem
    rcases List.mem_append.mp mem with old | new
    · exact .inl old
    · obtain rfl := List.mem_singleton.mp new
      exact .inr num
  | trans _ _ ab bc => exact ab.trans bc

private theorem epollObjects (k : KernelData) (edit : Epoll.State → Epoll.State) :
    TransferObjects k {k with openFiles := k.openFiles.mapEpolls edit} := by
  refine ⟨rfl,?_,?_,?_,fun _ h => h⟩
  · intro fd
    simp only [SocketTable.waitSocket?,OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map]
    cases hit : k.openFiles.openFiles[fd]? with
    | none => rfl
    | some f =>
      cases kind : f.target <;> simp [kind,OpenTarget.testEpoll,OpenFile.hasFlag,guard,bind,Option.bind]
  · intro id f hit
    simp only [Std.TreeMap.get?_eq_getElem?] at hit
    simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,hit,Option.map_some]
    refine ⟨_,rfl,?_,?_⟩
    · cases f.target <;> simp [OpenTarget.testEpoll]
    · cases kind : f.target <;> try (apply Or.inl; simp [kind,OpenTarget.testEpoll]; done)
      rename_i state
      exact .inr (.inl ⟨edit state,state,by simp [OpenTarget.testEpoll],rfl⟩)
  · intro id h
    simp only [Std.TreeMap.get?_eq_getElem?] at h
    simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,h,Option.map_none]

private theorem objects {k u} (edit : PipeEdit k u) : TransferObjects k u := by
  induction edit with
  | refl | queue | block => exact TransferObjects.same
  | epolls => exact epollObjects _ _
  | store k id pipe =>
    apply TransferObjects.same (pipes := ?_)
    intro p h
    simp only [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at *
    split <;> first | rfl | exact h
  | trans _ _ a b => exact a.trans b

theorem transferFrame {k u} (edit : PipeEdit k u) : TransferFrame k u :=
  ⟨rows edit,objects edit⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.PipeEdit
