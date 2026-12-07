import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- An edit of the two selected spaces preserves the page allocation and alias relation for inode 7. -/
def VmFileEdit (tid : Tid) (jt st : Task) (j s u v : KernelData) : Prop :=
  SpaceUpdatePair j s jt.space st.space u v ∧ TrackedFile tid 7 u v

namespace VmFileEdit
variable {tid : Tid} {jt st : Task} {j s u v : KernelData}

private theorem transport (h : VmFileEdit tid jt st j s u v) (jl : j.task? tid = some jt)
    (sl : s.task? tid = some st) {u' v' : KernelData} (frame : SpaceUpdatePair j s jt.space st.space u' v')
    (jc : u.backing.nextPage ≤ u'.backing.nextPage) (sc : v.backing.nextPage ≤ v'.backing.nextPage)
    (keep : ∀ {a b x y size lp rp}, u.space? jt.space = some a → v.space? st.space = some b →
      u'.space? jt.space = some x → v'.space? st.space = some y →
      u.fileSystem.contents.get? 7 = some (.known size lp) → v.fileSystem.contents.get? 7 = some (.known size rp) →
      FileAliases a b size lp rp → FileAliases x y size lp rp) : VmFileEdit tid jt st j s u' v' := by
  have fsj : u'.fileSystem = u.fileSystem := by rw [frame.jointTables,h.1.jointTables]
  have fss : v'.fileSystem = v.fileSystem := by rw [frame.soloTables,h.1.soloTables]
  refine ⟨frame,InodeAllocated.transport h.2.jointAllocated (congrArg (fun fs : FileSystem => fs.contents.get? 7) fsj) jc,
    InodeAllocated.transport h.2.soloAllocated (congrArg (fun fs : FileSystem => fs.contents.get? 7) fss) sc,?_⟩
  intro t r x y size lp rp ut vr ux vy lpRow rpRow
  rw [frame.jointTables] at ut
  rw [frame.soloTables] at vr
  cases Option.some.inj (ut.symm.trans jl)
  cases Option.some.inj (vr.symm.trans sl)
  rw [fsj] at lpRow
  rw [fss] at rpRow
  obtain ⟨a,b,_,ua,vb,_⟩ := h.1.images
  have oldJ : u.task? tid = some jt := by rw [h.1.jointTables]; exact jl
  have oldS : v.task? tid = some st := by rw [h.1.soloTables]; exact sl
  intro p q i fp fq
  exact keep ua vb ux vy lpRow rpRow (h.2.aliases oldJ oldS ua vb lpRow rpRow) (p := p) (q := q) (i := i) (fp := fp) (fq := fq)

theorem splitRange (h : VmFileEdit tid jt st j s u v) (jl : j.task? tid = some jt)
    (sl : s.task? tid = some st) (first count : Nat) : VmFileEdit tid jt st j s
      (u.modifySpace jt.space (·.splitRange first count)) (v.modifySpace st.space (·.splitRange first count)) := by
  apply transport h jl sl (h.1.splitRange first count) (Nat.le_refl _) (Nat.le_refl _)
  intro a b x y size lp rp ua vb ux vy _ _ aliases
  simp only [LinuxUserProofs.Execution.modifySpace_self,ua,vb,Option.map_some,Option.some.injEq] at ux vy
  exact ux ▸ vy ▸ aliases.splitRange first count

theorem unmap (h : VmFileEdit tid jt st j s u v) (jl : j.task? tid = some jt)
    (sl : s.task? tid = some st) (first count : Nat) : VmFileEdit tid jt st j s
      (u.unmapPages jt.space first count) (v.unmapPages st.space first count) := by
  apply transport h jl sl (h.1.unmap first count) (Nat.le_refl _) (Nat.le_refl _)
  intro a b x y size lp rp ua vb ux vy _ _ aliases
  simp only [KernelData.unmapPages,LinuxUserProofs.Execution.modifySpace_self,ua,vb,Option.map_some,
    Option.some.injEq] at ux vy
  exact ux ▸ vy ▸ aliases.unmapPages first count

theorem fresh (h : VmFileEdit tid jt st j s u v) (jl : j.task? tid = some jt)
    (sl : s.task? tid = some st) (first count : Nat) (perms : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (grows : Bool) : VmFileEdit tid jt st j s
      (u.mapFreshPages jt.space first count perms kind grows) (v.mapFreshPages st.space first count perms kind grows) := by
  apply transport h jl sl (h.1.fresh first count perms kind grows) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  intro a b x y size lp rp ua vb ux vy lpRow rpRow aliases
  simp only [KernelData.mapFreshPages,LinuxUserProofs.Execution.modifySpace_self] at ux vy
  change (u.space? jt.space).map _ = some x at ux
  change (v.space? st.space).map _ = some y at vy
  simp only [ua,vb,Option.map_some,Option.some.injEq] at ux vy
  exact ux ▸ vy ▸ aliases.mapFresh (h.2.jointAllocated lpRow) (h.2.soloAllocated rpRow) first count perms kind grows

theorem setBreak (h : VmFileEdit tid jt st j s u v) (jl : j.task? tid = some jt) (sl : s.task? tid = some st)
    (heap : AddressSpace.ProgramBreak) : VmFileEdit tid jt st j s
      (u.modifySpace jt.space fun x => {x with programBreak := heap})
      (v.modifySpace st.space fun x => {x with programBreak := heap}) := by
  obtain ⟨a,b,r,ua,vb,pages,pa,pb⟩ := h.1.images
  refine transport h jl sl ?_ (Nat.le_refl _) (Nat.le_refl _) ?_
  · refine ⟨congrArg (fun k : KernelData => k.modifySpace jt.space fun x => {x with programBreak := heap}) h.1.jointTables,
      congrArg (fun k : KernelData => k.modifySpace st.space fun x => {x with programBreak := heap}) h.1.soloTables,
      {a with programBreak := heap},{b with programBreak := heap},r,?_,?_,
      ⟨pages.regions,pages.executable,rfl,pages.imageDataBytes,pages.pages,pages.backed⟩,pa,pb⟩
    · rw [LinuxUserProofs.Execution.modifySpace_self,ua]; rfl
    · rw [LinuxUserProofs.Execution.modifySpace_self,vb]; rfl
  · intro a b x y size lp rp ua vb ux vy _ _ aliases
    simp only [LinuxUserProofs.Execution.modifySpace_self,ua,vb,Option.map_some,Option.some.injEq] at ux vy
    subst x; subst y; exact aliases

end VmFileEdit
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
