import ProvableZdr.Llama2c.Calls.AllocatorReplies.Updates
import ProvableZdr.Mallocng.ScratchDepth.Interior.BrkFrame

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

/-- The four address-space actions reachable after brk selects its task.
    A successful shrink or growth also updates the program break. -/
private inductive BrkChanges (sid : AddressSpaceId) : KernelData → KernelData → Prop where
  | same (k) : BrkChanges sid k k
  | split (k a n) : BrkChanges sid k (k.modifySpace sid (·.splitRange a n))
  | shrink (k a n) : BrkChanges sid k (k.unmapPages sid a n)
  | grow (k a n) : BrkChanges sid k (k.mapFreshPages sid a n ⟨true,true,false⟩)
  | setBreak (k br) : BrkChanges sid k (k.modifySpace sid fun sp => {sp with programBreak:=br})
  | trans {a b c} : BrkChanges sid a b → BrkChanges sid b c → BrkChanges sid a c

private theorem BrkChanges.memory {sid a b} (walk : BrkChanges sid a b) : Mallocng.ScratchDepth.Interior.MemoryOnly a b := by
  induction walk with
  | trans _ _ ha hb => exact ha.trans hb
  | _ => rfl

private theorem BrkChanges.transfer {task k out ckpt} (path : BrkChanges task.space k out)
    (cur : k.currentTask?=some task) (present : ∃ sp, k.space? task.space=some sp) (facts : SpaceFacts ckpt k) :
    Update ckpt k out ∧ out.currentTask?=some task ∧ (∃ sp, out.space? task.space=some sp) ∧
      (Basic.Space.FilesApart k → Basic.Space.FilesApart out) := by
  induction path with
  | same => exact ⟨Update.refl facts,cur,present,id⟩
  | trans _ _ first second =>
    obtain ⟨a,cur',present',apart⟩ := first cur present facts
    obtain ⟨b,h,sel,apart'⟩ := second cur' present' a.facts
    exact ⟨a.trans b,h,sel,apart' ∘ apart⟩
  | split k a n =>
    obtain ⟨sp,sel⟩ := present
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    exact ⟨splitUpdate cur sel facts a n,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,(Basic.Space.splitRange cur sel a n ok.2).filesApart⟩
  | shrink k a n =>
    obtain ⟨sp,sel⟩ := present
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    exact ⟨unmapUpdate cur sel facts a n,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,Basic.Space.unmap_filesApart cur sel ok a n⟩
  | grow k a n =>
    obtain ⟨sp,sel⟩ := present
    have sel' := (Musl.InitTls.mapFresh_current cur sel a n (⟨true,true,false⟩ : AddressSpace.Permissions)).1
    have cur' : (k.mapFreshPages task.space a n ⟨true,true,false⟩).currentTask?=some task := cur
    have ok : Basic.Space.RegionsOk sp := by simpa [Memory.space,KernelData.currentSpace?,cur,sel] using facts.ordered
    exact ⟨freshUpdate cur sel facts a n _ rfl,cur',⟨_,by simpa only [KernelData.currentSpace?,cur',Option.bind_some] using sel'⟩,
      Basic.Space.fresh_filesApart cur sel ok a n _ facts.allocated⟩
  | setBreak k br =>
    obtain ⟨sp,sel⟩ := present
    exact ⟨breakUpdate cur sel facts br,cur,⟨_,Musl.Mman.modify_space_some sel _⟩,(Basic.Space.brkSet cur sel br (fun _ => True)).filesApart⟩

private def Follows {α} (sid : AddressSpaceId) (body : SysM α) : Prop :=
  ∀ ctx v out, body.run ctx=.ok (v,out) → BrkChanges sid ctx.kernel out.kernel ∧ out.events=ctx.events

private theorem bindPath {α β sid} {op : SysM α} {fn : α → SysM β}
    (first : Follows sid op) (rest : ∀ v, Follows sid (fn v)) : Follows sid (op >>= fn) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases read : op.run ctx with
  | error e => rw [read] at ran; contradiction
  | ok pair =>
    obtain ⟨v,m⟩ := pair
    rw [read] at ran
    obtain ⟨p,one⟩ := first _ _ _ read
    obtain ⟨q,two⟩ := rest _ _ _ _ ran
    exact ⟨.trans p q,two.trans one⟩

private theorem purePath {α sid} (v : α) : Follows sid (pure v) := by
  intro _ _ _ ran; cases ran; exact ⟨.same _,rfl⟩
private theorem throwPath {α sid} (e : Stop) : Follows sid (throw e : SysM α) := by
  intro _ _ _ ran; cases ran
private theorem getPath {sid} : Follows sid (get : SysM Context) := by
  intro _ _ _ ran; cases ran; exact ⟨.same _,rfl⟩
private theorem answerPath {sid} : Follows sid readAnswer := by
  intro ctx _ _ ran
  cases ctx with | mk kernel answers events growths cpu => cases answers <;> cases ran; exact ⟨.same _,rfl⟩
private theorem modPath {sid} (f : KernelData → KernelData) (valid : ∀ k, BrkChanges sid k (f k)) :
    Follows sid (modifyKernel f) := by
  intro ctx _ _ ran; cases ran; exact ⟨valid _,rfl⟩
private theorem ifPath {α sid} (p : Prop) [Decidable p] {left right : SysM α}
    (a : Follows sid left) (b : Follows sid right) : Follows sid (if p then left else right) := by split <;> assumption

private theorem taskPath {α} {body : Task → SysM α} (path : ∀ t, Follows t.space (body t))
    {ctx t v out} (current : ctx.kernel.currentTask?=some t) (ran : (getCurrentTask >>= body).run ctx=.ok (v,out)) :
    BrkChanges t.space ctx.kernel out.kernel ∧ out.events=ctx.events := by
  have read : getCurrentTask.run ctx=.ok (t,ctx) := by
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,current]
    rfl
  rw [StateT.run_bind,read] at ran
  exact path t _ _ _ ran

set_option maxHeartbeats 2600000 in
private theorem brkPath {ctx t v out} (a : Brk.Arguments) (current : ctx.kernel.currentTask?=some t)
    (ran : (Brk.execute a).run ctx=.ok (v,out)) : BrkChanges t.space ctx.kernel out.kernel ∧ out.events=ctx.events := by
  unfold Brk.execute at ran
  apply taskPath (ctx:=ctx) (v:=v) (out:=out) _ current ran
  intro task
  unfold getAddressSpace getProcess
  unfold_brk_data_checks
  repeat' first
   | apply ifPath
   | exact getPath
   | exact answerPath
   | apply purePath
   | apply throwPath
   | exact modPath _ (fun _ => .split ..)
   | exact modPath _ (fun _ => .shrink ..)
   | exact modPath _ (fun _ => .grow ..)
   | exact modPath _ (fun _ => .setBreak ..)
   | (apply bindPath; rotate_left; intro; rotate_left)
   | dsimp (config := {failIfUnchanged:=true}) only
   | split

/-- Every raw brk result, including refusal after a split and a successful
    shrink. Changing the break within one page preserves that page's mapping. -/
theorem brk {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (facts : SpaceFacts ckpt k)
    (ran : Syscalls.execute k Brk.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Update ckpt k dest ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart dest) := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu=_ at ran
  cases h : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx=.error e := by rw [StateT.run_map,h]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨v,⟨next,left,ev,growths,cpu'⟩⟩ := pair
    obtain ⟨path,events⟩ := brkPath _ (ctx:=ctx) cur h
    change ev=[] at events
    subst ev
    have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
    obtain ⟨frame,present,_,apart⟩ := path.transfer cur ⟨_,found⟩ facts
    have ok : (Outcome.returns <$> body).run ctx=.ok (.returns v,⟨next,left,[],growths,cpu'⟩) := by rw [StateT.run_map,h]; rfl
    rcases runOutcome_release_every (fun _ u => Update ckpt k u ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart u)) ⟨frame,apart⟩ ok
      (path.memory.noKvm clean).allKvmReferenced (by rw [present]; rfl) with ⟨_,bad⟩|⟨_,_,post,good⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at good; cases good; exact post

end ProvableZdr.Llama2c.Calls.AllocatorReplies
