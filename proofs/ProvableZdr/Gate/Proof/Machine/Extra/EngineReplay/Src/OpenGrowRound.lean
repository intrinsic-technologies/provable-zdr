import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowPage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenTree

/-! # One attempt of the read-only open, on two related kernels

`open` checks its path (`checkUserString`) before it reads its choice. The path check reads one
eight-byte word. A word that reaches the page below a stack grows the stack, and the call runs
again (`growingStacks`). Both machines read the same word from paired pages, so they take the
same branch and read the same answer.

* `map_growingStacks`: the open handler's `Outcome.returns <$> growingStacks body` is the retry
  loop around `Outcome.returns <$> body`.
* `OpenRound`: a paired attempt whose growths start above the path.
* `checkUserString_round`: the path check on two related kernels. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection
open WriteCopy (Step failures)

/-! ## The retry loop commutes with the result map -/

private abbrev rounds {α : Type} :=
  (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom) (α := α)

private theorem rounds_succ {α : Type} (body : SysM α) (ctx : Context) (fuel : Nat)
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

private theorem rounds_map {α β : Type} (f : α → β) (body : SysM α) (ctx : Context) :
    ∀ fuel k answers, rounds (f <$> body) ctx fuel k answers =
      (fun p : α × Context => (f p.1,p.2)) <$> rounds body ctx fuel k answers
  | 0,_,_ => rfl
  | fuel+1,k,answers => by
    rw [rounds_succ,rounds_succ,StateT.run_map]
    generalize body.run {ctx with kernel := k,answers,failedGrowths := some []} = r
    cases r with
    | ok p => rfl
    | error stop =>
      cases stop <;> try rfl
      rename_i e
      cases e <;> try rfl
      rename_i space start count remaining
      show (match k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) with
        | some stack => rounds (f <$> body) ctx fuel (StackGrowth.grow k ⟨space⟩ start count stack.permissions stack.kind)
            (answers.eraseIdx (answers.length - remaining - 1))
        | none => .error (.gap "a stack growth under a copy that the call's own effects moved")) =
        (fun p : α × Context => (f p.1,p.2)) <$> (match k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) with
        | some stack => rounds body ctx fuel (StackGrowth.grow k ⟨space⟩ start count stack.permissions stack.kind)
            (answers.eraseIdx (answers.length - remaining - 1))
        | none => .error (.gap "a stack growth under a copy that the call's own effects moved"))
      cases k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) with
      | none => rfl
      | some stack => exact rounds_map f body ctx fuel _ _

/-- The retry loop around a call commutes with mapping its result. -/
theorem map_growingStacks {α β : Type} (f : α → β) (body : SysM α) :
    f <$> growingStacks body = growingStacks (f <$> body) := by
  funext ctx
  show (fun p : α × Context => (f p.1,p.2)) <$> rounds body ctx (ctx.answers.length + 1) ctx.kernel ctx.answers =
    rounds (f <$> body) ctx (ctx.answers.length + 1) ctx.kernel ctx.answers
  rw [rounds_map]

/-! ## A paired attempt whose growths start above the path -/

/-- `WriteCopy.Step` without a standalone file end, with each growth's first page in `G`. -/
inductive OpenRound {α β : Type} (ji si : AddressSpaceId) (cpu : CpuInfo) (G : Nat → Prop)
    (post : α → β → KernelData → KernelData → Prop) :
    Except Stop (α × Context) → Except Stop (β × Context) → Prop where
  | refused (stop other) (quiet : ∀ a b c d, stop ≠ .input (.grewStack a b c d)) :
      OpenRound ji si cpu G post (.error stop) other
  | grows (start count remaining : Nat) (above : G start) :
      OpenRound ji si cpu G post (.error (.input (.grewStack ji.val start count remaining)))
        (.error (.input (.grewStack si.val start count remaining)))
  | both (x y kj ks «ends» rest) (ok : post x y kj ks) :
      OpenRound ji si cpu G post (.ok (x,⟨kj,rest,[],failures ji «ends»,cpu⟩))
        (.ok (y,⟨ks,rest,[],failures si «ends»,cpu⟩))

namespace OpenRound

variable {ji si : AddressSpaceId} {cpu : CpuInfo} {G : Nat → Prop}

theorem toStep {α β : Type} {post : α → β → KernelData → KernelData → Prop}
    {l : Except Stop (α × Context)} {r : Except Stop (β × Context)}
    (h : OpenRound ji si cpu G post l r) : Step ji si cpu post l r := by
  cases h with
  | refused stop other quiet => exact .refused _ _ quiet
  | grows start count remaining _ => exact .grows _ _ _
  | both x y kj ks «ends» rest ok => exact .both _ _ _ _ _ _ ok

/-- The first page of a joint growth. -/
theorem above {α β : Type} {post : α → β → KernelData → KernelData → Prop}
    {r : Except Stop (β × Context)} {start count remaining : Nat}
    (h : OpenRound ji si cpu G post (.error (.input (.grewStack ji.val start count remaining))) r) : G start := by
  cases h with
  | refused stop other quiet => exact (quiet _ _ _ _ rfl).elim
  | grows _ _ _ above => exact above

theorem bind {α β γ δ : Type} {Q : α → β → KernelData → KernelData → Prop}
    {R : γ → δ → KernelData → KernelData → Prop} {mj : SysM α} {ms : SysM β}
    {fj : α → SysM γ} {fs : β → SysM δ} {cj cs : Context}
    (first : OpenRound ji si cpu G Q (mj.run cj) (ms.run cs))
    (next : ∀ x y kj ks «ends» rest, Q x y kj ks → OpenRound ji si cpu G R
      ((fj x).run ⟨kj,rest,[],failures ji «ends»,cpu⟩) ((fs y).run ⟨ks,rest,[],failures si «ends»,cpu⟩)) :
    OpenRound ji si cpu G R ((mj >>= fj).run cj) ((ms >>= fs).run cs) := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .refused _ _ quiet
  | grows start count remaining above => exact .grows _ _ _ above
  | both x y kj ks «ends» rest ok => exact next _ _ _ _ _ _ ok

end OpenRound

/-! ## The path check -/

private theorem stack_body (task : Task) (address length : Nat) :
    (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task .read address length = (do
      let context ← get
      let kernel := context.kernel
      let some space := kernel.space? task.space | return
      if space.accessiblePrefix kernel.backing .read address length == length then return
      let .grows start count _ _ := StackGrowth.accessOutcome kernel task.space
          ((kernel.limits? task).getD {}) .read address length
        | return
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (task.space, start + count)
      if failed.contains stack then return
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack task.space.val start count (← get).answers.length))
      modify fun context => { context with failedGrowths := some (stack :: failed) } : SysM Unit) :=
  rfl

private theorem contains_end (id : AddressSpaceId) («ends» : List Nat) (address : Nat) :
    (ends.map (id, ·)).contains (id,address) = ends.contains address := by
  simp

/-- Copy (`OpenWord.pathNul`, private). -/
theorem pathNulAt {sp : AddressSpace} {back : BackingStore} {addr : Nat} {name : UInt8} (nonzero : name ≠ 0)
    (literal : (sp.readPrefix back .read addr 3).bytes = [47,name,0]) :
    (sp.readPrefix back .read addr pathMax).bytes.idxOf? 0 = some 2 := by
  let bytes := (sp.readPrefix back .read addr pathMax).bytes
  have head : bytes.take 3 = [47,name,0] := (readPrefix_take sp back .read 3 pathMax addr (by decide)).symm.trans literal
  have all : bytes = [47,name,0] ++ bytes.drop 3 := by rw [← head,List.take_append_drop]
  change bytes.idxOf? 0 = some 2
  rw [all]
  simp [List.idxOf?,List.findIdx?_cons,nonzero]

/-- Each path byte lies on a page below `start`. -/
def PathBelow (p start : Nat) : Prop :=
  p / BackingStore.pageSize < start ∧ (p+1) / BackingStore.pageSize < start ∧
    (p+1+1) / BackingStore.pageSize < start

/-- **The path check on two related kernels.** Both read the same path word: they return,
remember the same failed growth, or grow the same stack, from a page above the path. -/
theorem checkUserString_round {rho a b} {j s : KernelData} {jt st : Task}
    (space : ChildSpace rho a b j.backing s.backing) (left : j.space? jt.space = some a)
    (right : s.space? st.space = some b) (currentJ : j.currentTask? = some jt)
    (currentS : s.currentTask? = some st) (ja : MappedPagesAllocated a j.backing)
    (sa : MappedPagesAllocated b s.backing)
    (limits : (j.limits? jt).getD {} = (s.limits? st).getD {})
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) (gap : j.stackGuardGap = s.stackGuardGap)
    {p : Nat} {name : UInt8} (nonzero : name ≠ 0) (literal : (a.readPrefix j.backing .read p 3).bytes = [47,name,0])
    (answers : List Answer) («ends» : List Nat) (cpu : CpuInfo) :
    OpenRound jt.space st.space cpu (PathBelow p) (fun _ _ kj ks => kj = j ∧ ks = s)
      ((checkUserString p pathMax).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((checkUserString p pathMax).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  have grow := space.stackAccessOutcome left right ja sa minimum gap ((s.limits? st).getD {}) .read p 8
  have accessible := space.accessiblePrefix ja sa .read p 8
  have nulJ := pathNulAt nonzero literal
  have nulS : (b.readPrefix s.backing .read p pathMax).bytes.idxOf? 0 = some 2 := by
    rw [← space.readPrefix]; exact nulJ
  have word : 8 * (2 / 8 + 1) ≤ pathMax := by decide
  unfold checkUserString
  simp only [StateT.run_bind,StateT.run_get,pure_bind,currentJ,currentS,left,right,nulJ,nulS,word,ite_true]
  rw [stack_body,stack_body]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,left,right,accessible,
    show 8 * (2 / 8 + 1) = 8 from rfl]
  cases full : (b.accessiblePrefix s.backing .read p 8 == 8) with
  | true => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,limits,grow]
    cases outcome : StackGrowth.accessOutcome s st.space ((s.limits? st).getD {}) .read p 8 with
    | notStack | refuses => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl⟩
    | grows start count perm kind =>
      have above := OpenGrowPage.growsAbovePath left literal (grow.trans outcome)
      simp only [failures,contains_end]
      cases seen : ends.contains (start + count) with
      | true => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl⟩
      | false =>
        cases answers with
        | nil => exact .refused _ _ (fun _ _ _ _ => nofun)
        | cons answer rest =>
          simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,readSucceedsOr,PipePass.readAnswer_run,
            PipePass.ok_bind]
          cases chosen : answer.succeedsOr? Errno.EFAULT with
          | none => exact .refused _ _ (fun _ _ _ _ => nofun)
          | some ok =>
            cases ok with
            | true => exact .grows start count rest.length above
            | false => exact .both _ _ _ _ ((start+count)::«ends») rest ⟨rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
