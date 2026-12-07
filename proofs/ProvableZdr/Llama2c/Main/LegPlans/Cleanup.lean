import ProvableZdr.Llama2c.Main.LegPlans.Sites
import LinuxUserProofs.VM.BlockTactics

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

inductive Cleanup where | sampler | tokenizer | transformer

namespace Cleanup

def site : Cleanup → Site | .sampler => .freeSampler | .tokenizer => .freeTokenizer | .transformer => .freeTransformer
def label : Cleanup → Nat | .sampler => 27 | .tokenizer => 28 | .transformer => 29
noncomputable def body : Cleanup → Body KernelData
  | .sampler => b27 Img.place_main | .tokenizer => b28 Img.place_main | .transformer => b29 Img.place_main
def pointer : Cleanup → Regs → BitVec 64
  | .sampler,v => word v 7 | .tokenizer,v => word v 5 | .transformer,v => word v 3

structure Args (v : Regs) (m : KernelData) (p pc : BitVec 64) (a : Call) : Prop where
  ptr : word a.args 7=p
  sp : a.rsp=word v 4-8
  store : a.mem=memStore m (word v 4-8) pc
  bx : word a.args 3=word v 3
  bp : word a.args 5=word v 5
  controls : savedControls a.args=savedControls v
  df : a.args[22]=v[22]

private theorem linked : Img.place_main.pc code 117=Site.freeSampler.pc ∧
    Img.place_main.pc code 119=Site.freeTokenizer.pc ∧ Img.place_main.pc code 121=Site.freeTransformer.pc := by
  decide +kernel

/-- These three CALLs reuse the same return slot and pass, respectively,
    the sampler allocation, the tokenizer and the transformer. -/
theorem callBlock (s : Cleanup) (v : Regs) (m : KernelData) (outer : Frames)
    (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, Args v m (s.pointer v) s.site.pc c ∧
      (bodyAt s.label s.body v m outer).blockStep Img.image =
        .ofOption (Thread.enterFn Img.image s.site.name c.args c.mem (s.site.frames outer)) ∧ c.ret=s.site.pc := by
  obtain ⟨a,step,ptr,sp,bx,bp,ctrl,df⟩ : ∃ a : Regs,
      (bodyAt s.label s.body v m outer).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image s.site.name a (memStore m (word v 4-8) s.site.pc) (s.site.frames outer)) ∧
      word a 7=s.pointer v ∧ word a 4=word v 4-8 ∧ word a 3=word v 3 ∧ word a 5=word v 5 ∧
      savedControls a=savedControls v ∧ a[22]=v[22] := by
    unfold word at wr
    cases s <;> simp only [label,body,bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    all_goals first | rw [b27_eval] | rw [b28_eval] | rw [b29_eval]
    all_goals dsimp only
    all_goals rw [ite_eq_left wr,Thread.transfer_call_fn]
    all_goals first | rw [linked.1] | rw [linked.2.1] | rw [linked.2.2]
    all_goals exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let c : Call := ⟨a,memStore m (word v 4-8) s.site.pc⟩
  have pc : c.ret=s.site.pc := by
    change memLoad _ (word a 4) 64=_; rw [sp]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr
  exact ⟨c,⟨ptr,sp,rfl,bx,bp,ctrl,df⟩,step,pc⟩

theorem call (s : Cleanup) (v : Regs) (m : KernelData) (outer : Frames)
    (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, Args v m (s.pointer v) s.site.pc c ∧ Entered s.site (bodyAt s.label s.body v m outer) c outer 2 := by
  obtain ⟨c,args,step,pc⟩ := callBlock s v m outer wr
  exact ⟨c,args,Entered.ofBlock (c:=c) step (by cases s <;> decide) pc⟩

theorem samplerLoad (v : Regs) (m : KernelData) (outer : Frames) (rd : Readable m (word v 4+56) 8) :
    ∃ w : Regs,
      (bodyAt 26 (b26 Img.place_main) v m outer).blockStep Img.image=.next (bodyAt 27 (b27 Img.place_main) w m outer) ∧
      word w 7=memLoad m (word v 4+56) 64 ∧ word w 4=word v 4 ∧ word w 3=word v 3 ∧ word w 5=word v 5 ∧
      savedControls w=savedControls v ∧ w[22]=v[22] := by
  unfold word at rd
  simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
  rw [b26_eval,ite_eq_left rd,Thread.transfer_jump_local,Thread.enter_of_func lookup]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem samplerCall (v : Regs) (m : KernelData) (outer : Frames) (rd : Readable m (word v 4+56) 8)
    (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, Args v m (memLoad m (word v 4+56) 64) Site.freeSampler.pc c ∧
      Entered .freeSampler (bodyAt 26 (b26 Img.place_main) v m outer) c outer 3 := by
  obtain ⟨w,step,p,stack,bx,bp,ctrl,df⟩ := samplerLoad v m outer rd
  obtain ⟨c,args,reach⟩ := call .sampler w m outer (stack ▸ wr)
  have run := StepsLe.blockAt lookup step (by decide : max 1 (counts 26).length≤1)
  exact ⟨c,⟨args.ptr.trans p,args.sp.trans (congrArg (·-8) stack),by rw [args.store,stack]; rfl,
    args.bx.trans bx,args.bp.trans bp,args.controls.trans ctrl,args.df.trans df⟩,reach.prepend run⟩

end Cleanup
end ProvableZdr.Llama2c.Main.LegPlans
