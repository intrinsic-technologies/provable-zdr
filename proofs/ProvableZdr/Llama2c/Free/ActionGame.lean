import ProvableZdr.Llama2c.Free.Actions
import ProvableZdr.Llama2c.Free.Call
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract
import ProvableZdr.Llama2c.Main.Cleanup.CloseContract

namespace ProvableZdr.Llama2c.Free.Action
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.free_transformer

noncomputable def spec : Action → CallsSpec true
  | .classifier => callee
  | .mapping => ReadCheckpoint.relax Musl.Mman.Unmap.munmapDFSpec
  | .fd => ReadCheckpoint.relax (Llama2c.Main.Cleanup.Close.spec Img.image.code)

/-- The release table's fd action exposes the physical close footprint on
every accepted return, including the errno stores on failure. -/
theorem closeFrame {v m o rs} (post : (spec .fd).post (v,m) o rs) :
    Llama2c.Main.Cleanup.Close.Physical m o.store (Llama2c.Main.Cleanup.Close.writes v m (word o.values 0)) := post.2.2

theorem closeFileCells {v m o rs} (entry : (Musl.closeSpec Img.code).pre (v,m) v m)
    (post : (spec .fd).post (v,m) o rs) (apart : Basic.Space.FilesApart m) :
    ∀ p∈m.fileSystem.pages, ∀ off<BackingStore.pageSize, o.store.backing.read p off=m.backing.read p off := by
  have writable := Llama2c.Main.Cleanup.Close.writesWritable entry.2.2.1 (word o.values 0)
  intro p member off valid
  exact (closeFrame post).cells p off valid (fun r hr j hj hit => writable_noFile apart (writable r hr) hj hit member)

def caller : (a : Action) → a.spec.Ctx → Call
  | .classifier,c => c.call
  | .mapping,c => c
  | .fd,c => ⟨c.1,c.2⟩

theorem satisfies (a : Action) : SatisfiesCalls Img.image a.symbol a.spec := by
  cases a with
  | classifier => exact ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)
  | mapping => exact ReadCheckpoint.relax_satisfies Musl.Mman.Unmap.munmap_df_satisfies
  | fd => exact ReadCheckpoint.relax_satisfies Llama2c.Main.Cleanup.Close.contract

private theorem tag (a : Action) {c : a.spec.Ctx} {o rs} (h : a.spec.post c o rs) :
    o.tag=some (⟨64,(a.caller c).ret⟩ : Value) := by
  cases a with
  | classifier => obtain ⟨_,H,post,_⟩ := h; exact post.returns.1
  | mapping => obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,abi,_⟩,_⟩ := h; exact abi.1
  | fd =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,wrapper⟩ := h.1
    exact wrapper.2.2.2.1

private theorem sizeZero (a : Action) (c : a.spec.Ctx) : a.spec.size c≤0 := by cases a <;> exact Nat.le_refl _

abbrev Replies := List (KernelState × Decision)

/-- A guard either skipped its call with no replies or admitted this exact
    child with the tested arguments and the child's own full postcondition. -/
inductive Event (a : Action) (v : Regs) (m : KernelData) : Replies → Prop where
  | skipped : a.Skip v m → Event a v m []
  | returned {w z : Regs} {c : a.spec.Ctx} {o rs} :
      ¬a.Skip v m → Tested a v m w → Called a w m z → a.caller c=⟨z,a.pushed w m⟩ →
      a.spec.post c o rs → Event a v m rs

noncomputable def cost (a : Action) (n : Nat) := 3+(2+(callsBudget Img.image a.symbol a.spec 0+(n+1)))

theorem game {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (Q : List α → Thread KernelData → Prop)
    (a : Action) (v : Regs) (m : KernelData) (s : Frames) (n : Nat) (rd : a.GuardRoom v m) (cur : CallsTaskEntry m tid)
    (skip : ∀ w, Tested a v m w → a.Skip v m →
      CallsSegment L tid obs Q n base (Owner.transformer.block (a.label+2) w m s))
    (use : ∀ w, Tested a v m w → ¬a.Skip v m → Writable Img.image.code m (word w 4-8) 8 ∧
      (a=.mapping → Readable m (word w 3+280) 8) ∧ ∀ z, Called a w m z →
      ∃ c : a.spec.Ctx, a.caller c=⟨z,a.pushed w m⟩ ∧ a.spec.pre c z (a.pushed w m) ∧ ∀ o rs,
        a.spec.post c o rs → CallsTaskEntry o.store tid →
        CallsSegment L tid obs Q n (base++callsObserved obs rs) (Owner.transformer.block (a.label+2) o.values o.store s)) :
    CallsSegment L tid obs Q (a.cost n) base (Owner.transformer.block a.label v m s) := by
  obtain ⟨w,step,tested⟩ := guard a v m s rd
  have valid : a.label+2<16 := by cases a <;> decide
  have loc (i : Nat) (bound : i<16) (l : ExpiryLocalImage Img.image) :=
    l Owner.transformer.symbol _ i (Owner.transformer.body i) Owner.transformer.lookup (Owner.transformer.present i bound)
  have frontLen : max 1 ((Owner.transformer.func.counts a.label).length-0)≤3 := by cases a <;> decide
  by_cases missed : a.Skip v m
  · rw [ite_eq_left missed] at step
    have path := StepsN.of_blockStep (F:=Owner.transformer.func) Owner.transformer.lookup step
    exact (CallsInvariant.steps (loc a.label (by omega)) path (skip w tested missed)).mono (by
      unfold cost; change max 1 ((Owner.transformer.func.counts a.label).length-0)+n≤_; omega)
  · rw [ite_eq_right missed] at step
    have path := StepsN.of_blockStep (F:=Owner.transformer.func) Owner.transformer.lookup step
    obtain ⟨wr,sz,admits⟩ := use w tested missed
    obtain ⟨z,jump,args⟩ := call a w m s wr sz
    obtain ⟨c,hc,pre,next⟩ := admits z args
    obtain ⟨u,found,run⟩ := Calls.budget (satisfies a) 0 c z _ (sizeZero a c) pre (a.frames s)
    rw [found] at jump
    have nestedPath := StepsN.of_blockStep (F:=Owner.transformer.func) Owner.transformer.lookup jump
    have active : CallsTaskEntry (a.pushed w m) tid := by
      obtain ⟨_,eq⟩ := memStore_kernel_eq m (word w 4-8) a.pc
      unfold pushed; rw [eq]; exact cur.of_tasks rfl rfl
    have st := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
    have inner : CallsSegment L tid obs Q (callsBudget Img.image a.symbol a.spec 0+(n+1)) base u := by
      apply Calls.resumeOrStop (run K L tid active.current active.alone α obs base) (st ▸ active)
      · intro o rs post now
        have savedPC : (a.caller c).ret=a.pc := by
          rw [hc]; change memLoad _ (word z 4) 64=_; rw [args.sp]
          exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr
        have label := (tag a post).trans (congrArg (fun x : BitVec 64 => some (⟨64,x⟩ : Value)) savedPC)
        have ret : Thread.ret Img.image (a.frames s) o=.next (Owner.transformer.block (a.label+2) o.values o.store s) := by
          change Thread.ret Img.image (.call Owner.transformer.symbol _ _::s) o=_
          rw [Thread.ret_call,label,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func Owner.transformer.lookup,
            Owner.transformer.present _ valid]; rfl
        exact ⟨_,ret,next o rs post now⟩
      · intro _ _ _ h; cases a <;> exact h.elim
      · intro _ _ _ h; cases a <;> exact h.elim
    have callLen : max 1 ((Owner.transformer.func.counts (a.label+1)).length-0)≤2 := by cases a <;> decide
    have child := CallsInvariant.steps (loc (a.label+1) (by omega)) nestedPath inner
    exact (CallsInvariant.steps (loc a.label (by omega)) path child).mono (by
      unfold cost; change max 1 ((Owner.transformer.func.counts a.label).length-0)+
        (max 1 ((Owner.transformer.func.counts (a.label+1)).length-0)+_)≤_; omega)

end ProvableZdr.Llama2c.Free.Action
