import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Rows
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyCopy

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem memory {k u : KernelData} (edit : Procs.MemoryFrame k u)
    (exes : ∀ j, (u.space? j).bind (·.executable) = (k.space? j).bind (·.executable))
    (peers : ∀ t, k.currentTask? = some t → ∀ sid, sid ≠ t.space → u.space? sid = k.space? sid) :
    IoRows k u := by
  cases edit
  refine ⟨rfl,fun _ => rfl,exes,?_,rfl,rfl⟩
  intro tid t on row
  have current : k.currentTask? = some t := by simp only [KernelData.currentTask?,on,Option.bind_some,row]
  exact ⟨fun _ _ => rfl,peers t current,t,row,rfl,rfl,rfl,rfl,fun _ old => .inl old,.inl rfl⟩

theorem copy {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) : IoRows k u := by
  apply memory (Procs.MemoryFrame.copy copied) (Quiet.copy copied).exe
  intro t active id ne
  exact ((ReplyCopy.Frame.refl k t.space).copy active copied).peers id (Ne.symm ne)

private theorem page_away (k : KernelData) {sid other : AddressSpaceId} (ne : sid ≠ other) (page : Nat) :
    ((k.copyFilePage sid page).getD k).space? other = k.space? other := by
  cases copied : k.copyFilePage sid page with
  | none => rfl
  | some u =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    simp [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,ne]

theorem failedStore (k : KernelData) (addr count : Nat) : IoRows k (k.failedStore addr count) := by
  apply memory (Procs.MemoryFrame.failedStore k addr count) (Quiet.failedStore k addr count).exe
  intro t active sid ne
  unfold KernelData.failedStore
  rw [active]
  try dsimp only
  split <;> try rfl
  try dsimp only
  split <;> try rfl
  apply List.foldlRecOn (motive := fun g => KernelData.space? g sid = k.space? sid) _ _ rfl
  intro g old page _
  exact (page_away g (Ne.symm ne) page).trans old

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoRows
