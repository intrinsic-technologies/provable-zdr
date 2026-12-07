import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteLayout
import ProvableZdr.Gate.TraceProofs.PipeWritePass
import LinuxUserProofs.Process.FileEndPair
import LinuxUserProofs.Process.StackGrowthPages

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A copy attempt records failed stack ends using each caller's address-space ID. -/
def failures (id : AddressSpaceId) («ends» : List Nat) : Option (List (AddressSpaceId × Nat)) :=
  some (ends.map (id, ·))

inductive Step {α β : Type} (ji si : AddressSpaceId) (cpu : CpuInfo)
    (post : α → β → KernelData → KernelData → Prop) :
    Except Stop (α × Context) → Except Stop (β × Context) → Prop where
  | refused (stop other) (quiet : ∀ a b c d, stop ≠ .input (.grewStack a b c d)) :
      Step ji si cpu post (.error stop) other
  | soloFileEnd {reason : String} (other) : Step ji si cpu post other (.error (.gap reason))
  | grows (start count remaining : Nat) :
      Step ji si cpu post (.error (.input (.grewStack ji.val start count remaining)))
        (.error (.input (.grewStack si.val start count remaining)))
  | both (x y kj ks «ends» rest) (ok : post x y kj ks) :
      Step ji si cpu post (.ok (x,⟨kj,rest,[],failures ji «ends»,cpu⟩))
        (.ok (y,⟨ks,rest,[],failures si «ends»,cpu⟩))

private theorem contains_end (id : AddressSpaceId) («ends» : List Nat) (address : Nat) :
    (ends.map (id, ·)).contains (id,address) = ends.contains address := by
  simp

private theorem access_body (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    checkUserAccessFor task access address length = (do
      if ((← get).kernel.pastEndStop? task.space access address length).isSome then
        throw (.gap KernelData.pastEndGapReason)
      let context ← get
      let kernel := context.kernel
      let some space := kernel.space? task.space | return
      if space.accessiblePrefix kernel.backing access address length == length then return
      let .grows start count _ _ := StackGrowth.accessOutcome kernel task.space
          ((kernel.limits? task).getD {}) access address length
        | return
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (task.space, start + count)
      if failed.contains stack then return
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack task.space.val start count (← get).answers.length))
      modify fun context => { context with failedGrowths := some (stack :: failed) } : SysM Unit) :=
    rfl

/-- The kernel copy check can refuse, remember a failed growth and continue, or request
a real stack extension and restart at exactly the same answer suffix on both sides. -/
theorem checkUserAccess_at {rho a b} {j s : KernelData} {jt st : Task}
    (space : ChildSpace rho a b j.backing s.backing) (left : j.space? jt.space = some a)
    (right : s.space? st.space = some b) (currentJ : j.currentTask? = some jt)
    (currentS : s.currentTask? = some st) (ja : MappedPagesAllocated a j.backing)
    (sa : MappedPagesAllocated b s.backing)
    (limits : (j.limits? jt).getD {} = (s.limits? st).getD {})
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) (gap : j.stackGuardGap = s.stackGuardGap)
    (access : AddressSpace.Access) (address length : Nat) (answers : List Answer)
    («ends» : List Nat) (cpu : CpuInfo) :
    Step jt.space st.space cpu (fun _ _ kj ks => kj = j ∧ ks = s)
      ((checkUserAccess access address length).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((checkUserAccess access address length).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  have grow := space.stackAccessOutcome left right ja sa minimum gap ((s.limits? st).getD {}) access address length
  have accessible := space.accessiblePrefix ja sa access address length
  simp only [checkUserAccess,StateT.run_bind,StateT.run_get,pure_bind,currentJ,currentS,access_body]
  cases ej : (j.pastEndStop? jt.space access address length).isSome with
  | true => exact .refused _ _ (fun _ _ _ _ => nofun)
  | false =>
  cases eof : (s.pastEndStop? st.space access address length).isSome with
  | true => exact .soloFileEnd _
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_get,pure_bind,left,right,accessible]
    cases full : (b.accessiblePrefix s.backing access address length == length) with
    | true => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,limits,grow]
      cases outcome : StackGrowth.accessOutcome s st.space ((s.limits? st).getD {}) access address length with
      | notStack | refuses => exact .both _ _ _ _ «ends» _ ⟨rfl,rfl⟩
      | grows start count perm kind =>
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
              | true => exact .grows start count rest.length
              | false => exact .both _ _ _ _ ((start+count)::«ends») rest ⟨rfl,rfl⟩


theorem Step.bind {ji si cpu} {α β γ δ : Type} {Q : α → β → KernelData → KernelData → Prop}
    {R : γ → δ → KernelData → KernelData → Prop} {mj : SysM α} {ms : SysM β}
    {fj : α → SysM γ} {fs : β → SysM δ} {cj cs : Context}
    (first : Step ji si cpu Q (mj.run cj) (ms.run cs))
    (next : ∀ x y kj ks «ends» rest, Q x y kj ks → Step ji si cpu R
      ((fj x).run ⟨kj,rest,[],failures ji «ends»,cpu⟩) ((fs y).run ⟨ks,rest,[],failures si «ends»,cpu⟩)) :
    Step ji si cpu R ((mj >>= fj).run cj) ((ms >>= fs).run cs) := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .refused _ _ quiet
  | soloFileEnd other => exact .soloFileEnd _
  | grows start count remaining => exact .grows _ _ _
  | both x y kj ks «ends» rest ok => exact next _ _ _ _ _ _ ok

def Iter {α β : Type} (Q : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .done x, .done y | .yield x, .yield y => Q x y
  | _, _ => False

theorem Step.forIn {α β δ : Type} {ji si cpu} {j s : KernelData}
    (fj : α → β → SysM (ForInStep β)) (fs : α → δ → SysM (ForInStep δ)) (Q : β → δ → Prop)
    (step : ∀ x a b «ends» rest, Q a b → Step ji si cpu (fun l r kj ks => Iter Q l r ∧ kj = j ∧ ks = s)
      ((fj x a).run ⟨j,rest,[],failures ji «ends»,cpu⟩) ((fs x b).run ⟨s,rest,[],failures si «ends»,cpu⟩))
    (xs : List α) (a b) («ends» : List Nat) (answers : List Answer) (init : Q a b) :
    Step ji si cpu (fun x y kj ks => Q x y ∧ kj = j ∧ ks = s)
      ((ForIn.forIn xs a fj).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((ForIn.forIn xs b fs).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  induction xs generalizing a b «ends» answers with
  | nil => exact .both _ _ _ _ «ends» _ ⟨init,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply Step.bind (step x a b «ends» answers init)
    rintro l r kj ks now rest ⟨paired,rfl,rfl⟩
    cases l <;> cases r
    · exact .both _ _ _ _ now _ ⟨paired,rfl,rfl⟩
    · exact False.elim paired
    · exact False.elim paired
    · exact ih _ _ _ _ paired

/-- The read side of both write syscalls, including a copy that faults under a stack. -/
theorem readBuffers_pair {j s ji si cpu} (src : PipePass.SourcePair j s)
    (check : ∀ address length answers «ends», Step ji si cpu (fun _ _ kj ks => kj = j ∧ ks = s)
      ((checkUserAccess .read address length).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((checkUserAccess .read address length).run ⟨s,answers,[],failures si «ends»,cpu⟩))
    (bufs : List UserBuffer) (n : Nat) (seg : Option Nat) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (fun x y kj ks => x = y ∧ kj = j ∧ ks = s)
      ((Files.readBuffers bufs n seg).run ⟨j,answers,[],failures ji «ends»,cpu⟩)
      ((Files.readBuffers bufs n seg).run ⟨s,answers,[],failures si «ends»,cpu⟩) := by
  unfold Files.readBuffers
  apply Step.bind (Q := fun x y kj ks => x = y ∧ kj = j ∧ ks = s)
  · apply Step.forIn _ _ Eq _ bufs _ _ «ends» answers rfl
    rintro x ⟨result,segment,remaining,parts⟩ _ now rest rfl
    dsimp only
    cases zero : remaining == 0 with
    | true => exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
    | false =>
    cases short : min remaining x.length == 0 with
    | true => exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
    | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    apply Step.bind (check x.address (min remaining x.length) rest now)
    rintro ⟨⟩ ⟨⟩ kj ks after remainingAns ⟨rfl,rfl⟩
    cases fault : seg == some segment with
    | true => exact .both _ _ _ _ after _ ⟨rfl,rfl,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,PipePass.getAddressSpace_run src.jointSelected,
        PipePass.getAddressSpace_run src.soloSelected,PipePass.ok_bind,StateT.run_get,pure_bind,src.same]
      generalize (if AddressSpace.isUserRange x.address (min remaining x.length) = true then
        src.soloSpace.readBytes ks.backing x.address (min remaining x.length) else none) = found
      cases found <;> exact .both _ _ _ _ after _ ⟨rfl,rfl,rfl⟩
  · rintro ⟨result,segment,remaining,parts⟩ _ kj ks now rest ⟨rfl,rfl,rfl⟩
    dsimp only
    cases result with
    | some value => exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩
    | none =>
      cases chosen : seg.isSome with
      | true => exact .refused _ _ (fun _ _ _ _ => nofun)
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        split <;> exact .both _ _ _ _ now _ ⟨rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteCopy
