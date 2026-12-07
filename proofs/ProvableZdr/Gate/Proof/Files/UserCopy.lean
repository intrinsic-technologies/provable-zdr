import ProvableZdr.Gate.Proof.Files.StackReferences

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser

/-- A user-memory copy can replace backing pages and page entries while preserving
the filesystem, socket table, and all bounds on referenced file identities. -/
structure CopyFrame (before after : KernelData) : Prop where
  filesystem : after.fileSystem = before.fileSystem
  sockets : after.sockets = before.sockets
  refs : ∀ {n}, BoundedReferences n before → BoundedReferences n after

theorem CopyFrame.refl (k : KernelData) : CopyFrame k k := ⟨rfl,rfl,id⟩

theorem CopyFrame.trans {a b c} (ab : CopyFrame a b) (bc : CopyFrame b c) : CopyFrame a c :=
  ⟨bc.filesystem.trans ab.filesystem,bc.sockets.trans ab.sockets,fun old => bc.refs (ab.refs old)⟩

theorem CopyFrame.modifyTask (k : KernelData) (tid f) : CopyFrame k (k.modifyTask tid f) :=
  ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

theorem CopyFrame.setTask (k : KernelData) (tid t) : CopyFrame k (k.setTask tid t) :=
  ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

private theorem backing (k : KernelData) (b) : CopyFrame k {k with backing := b} :=
  ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

local macro "modifySpaceRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.modSpace))

theorem cow_page (k : KernelData) (sid page) :
    CopyFrame k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp,_,⟨mapping,b⟩,_,eq⟩ := h
    cases eq
    exact (backing k b).trans ⟨rfl,rfl,fun old =>
      modifySpaceRefs old sid (·.setPage page (.ofMapping mapping)) (fun _ bound => bound)⟩

theorem cow_pages (k : KernelData) (sid address count) : CopyFrame k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      CopyFrame base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact CopyFrame.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact CopyFrame.refl _ | apply go

theorem copy_frame {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    CopyFrame k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task,_,space,_,b,_,rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans (backing _ b)

theorem failed_store_frame (k : KernelData) (addr n) : CopyFrame k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  split <;> try exact .refl _
  split <;> try exact .refl _
  dsimp only
  split <;> try exact .refl _
  apply List.foldlRecOn (motive := CopyFrame k) _ _ (.refl _)
  exact fun state prev page _ => prev.trans (cow_page state _ page)

end ProvableZdr.Gate.Proof.Files
