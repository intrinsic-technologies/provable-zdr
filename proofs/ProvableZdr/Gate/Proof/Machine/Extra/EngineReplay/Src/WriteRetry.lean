import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteCopy

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A completed copy handler restores the outer failed-growth list. -/
inductive Finished {α β : Type} (cpu : CpuInfo) (post : α → β → KernelData → KernelData → Prop) :
    Except Stop (α × Context) → Except Stop (β × Context) → Prop where
  | refused (stop other) : Finished cpu post (.error stop) other
  | soloFileEnd {reason : String} (other) : Finished cpu post other (.error (.gap reason))
  | both (x y kj ks rest) (ok : post x y kj ks) :
      Finished cpu post (.ok (x,⟨kj,rest,[],none,cpu⟩)) (.ok (y,⟨ks,rest,[],none,cpu⟩))

private abbrev rounds {α : Type} :=
  (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom) (α := α)

private theorem round_succ {α : Type} (body : SysM α) (ctx : Context) (fuel : Nat)
    (k : KernelData) (answers : List Answer) :
    rounds body ctx (fuel + 1) k answers =
      match body.run {ctx with kernel := k,answers,failedGrowths := some []} with
      | .error (.input (.grewStack space start count remaining)) =>
        let id : AddressSpaceId := ⟨space⟩
        match k.mappingAt? id ((start + count) * BackingStore.pageSize) with
        | some stack => rounds body ctx fuel (StackGrowth.grow k id start count stack.permissions stack.kind)
            (answers.eraseIdx (answers.length - remaining - 1))
        | none => .error (.gap "a stack growth under a copy that the call's own effects moved")
      | .ok (value,after) => .ok (value,{after with failedGrowths := ctx.failedGrowths})
      | .error stop => .error stop := rfl

/-- Select the two real stack mappings. Both installations allocate their own fresh pages,
and the new selected spaces still have a page-renaming witness. -/
theorem pairedInstallation {rho a b} {j s : KernelData} {ji si : AddressSpaceId}
    (pages : ChildSpace rho a b j.backing s.backing) (ja : j.space? ji = some a)
    (sa : s.space? si = some b) (jalloc : PtesAllocated a j.backing) (salloc : PtesAllocated b s.backing)
    (start count : Nat) {lm : AddressSpace.Mapping}
    (found : j.mappingAt? ji ((start+count)*BackingStore.pageSize) = some lm) :
    ∃ rm, s.mappingAt? si ((start+count)*BackingStore.pageSize) = some rm ∧
      lm.permissions = rm.permissions ∧ lm.kind = rm.kind ∧
      let left := StackGrowth.grow j ji start count lm.permissions lm.kind
      let right := StackGrowth.grow s si start count rm.permissions rm.kind
      ∃ rho' x y, left.space? ji = some x ∧ right.space? si = some y ∧ ChildSpace rho' x y left.backing right.backing := by
  have same : (a.mappingAt? ((start+count)*BackingStore.pageSize)).map mappingView =
      (b.mappingAt? ((start+count)*BackingStore.pageSize)).map mappingView := pages.mappings _
  simp only [KernelData.mappingAt?,ja,Option.bind_some] at found
  rw [found] at same
  cases atSolo : b.mappingAt? ((start+count)*BackingStore.pageSize) with
  | none => simp [atSolo] at same
  | some rm =>
    simp only [atSolo,Option.map_some,Option.some.injEq] at same
    have perm := congrArg AddressSpace.Mapping.permissions same
    have kind := congrArg AddressSpace.Mapping.kind same
    change lm.permissions = rm.permissions at perm
    change lm.kind = rm.kind at kind
    refine ⟨rm,by simp [KernelData.mappingAt?,sa,atSolo],perm,kind,?_⟩
    rw [← perm,← kind]
    exact pages.stackGrow ja sa jalloc salloc start count lm.permissions lm.kind

/-- Follow the pinned retry loop for as many successful stack allocations as the packet
requests. Every retry erases the same index and each final kernel restores its outer flags. -/
theorem growingStacks_pair {α β : Type} {ji si : AddressSpaceId} {cpu : CpuInfo}
    (bodyJ : SysM α) (bodyS : SysM β) (inv : KernelData → KernelData → Prop)
    (post : α → β → KernelData → KernelData → Prop)
    (one : ∀ j s answers, inv j s → Step ji si cpu post
      (bodyJ.run ⟨j,answers,[],failures ji [],cpu⟩) (bodyS.run ⟨s,answers,[],failures si [],cpu⟩))
    (install : ∀ j s start count remaining answers m, inv j s →
      bodyJ.run ⟨j,answers,[],failures ji [],cpu⟩ = .error (.input (.grewStack ji.val start count remaining)) →
      j.mappingAt? ji ((start+count)*BackingStore.pageSize) = some m →
      ∃ n, s.mappingAt? si ((start+count)*BackingStore.pageSize) = some n ∧
        inv (StackGrowth.grow j ji start count m.permissions m.kind)
          (StackGrowth.grow s si start count n.permissions n.kind))
    (j s : KernelData) (answers : List Answer) (init : inv j s) :
    Finished cpu post ((growingStacks bodyJ).run ⟨j,answers,[],none,cpu⟩)
      ((growingStacks bodyS).run ⟨s,answers,[],none,cpu⟩) := by
  let cj : Context := ⟨j,answers,[],none,cpu⟩
  let cs : Context := ⟨s,answers,[],none,cpu⟩
  suffices go : ∀ fuel kj ks ans, inv kj ks →
      Finished cpu post (rounds bodyJ cj fuel kj ans) (rounds bodyS cs fuel ks ans) from
    go (answers.length + 1) _ _ _ init
  intro fuel
  induction fuel with
  | zero => intro kj ks ans rel; exact .refused _ _
  | succ fuel ih =>
    intro kj ks ans rel
    rw [round_succ,round_succ]
    have paired := one kj ks ans rel
    generalize left : bodyJ.run ⟨kj,ans,[],failures ji [],cpu⟩ = l at paired
    generalize right : bodyS.run ⟨ks,ans,[],failures si [],cpu⟩ = r at paired
    change bodyJ.run {cj with kernel := kj,answers := ans,failedGrowths := some []} = l at left
    change bodyS.run {cs with kernel := ks,answers := ans,failedGrowths := some []} = r at right
    rw [left,right]
    cases paired with
    | refused stop other quiet =>
      split
      · next space start count remaining eq => cases eq; exact (quiet _ _ _ _ rfl).elim
      · next eq => cases eq
      · exact .refused _ _
    | soloFileEnd other => exact .soloFileEnd _
    | grows start count remaining =>
      dsimp only
      cases jm : kj.mappingAt? ji ((start+count)*BackingStore.pageSize) with
      | none => exact .refused _ _
      | some m =>
        obtain ⟨n,sm,kept⟩ := install _ _ _ _ _ _ _ rel left jm
        rw [sm]
        exact ih _ _ _ kept
    | both x y kj' ks' «ends» rest h => exact .both _ _ _ _ _ h

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
