import ProvableZdr.Llama2c.Main.LegPlans.Sites
import ProvableZdr.Llama2c.Img.Evals3
import ProvableZdr.Llama2c.Img.Evals6

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

private theorem pcs : Img.place_main.pc code 81=Site.transformer.pc ∧
    Img.place_main.pc code 90=Site.tokenizer.pc := by decide +kernel

/-- State crossing the constructor CALLs. Main keeps its two object bases,
    step count, seed and packed temperature/top-p pair in saved registers. -/
structure BuilderArgs (v : Regs) (m : KernelData) (pc obj path bx bp pair : BitVec 64) (c : Call) : Prop where
  obj : word c.args 7=obj
  path : word c.args 6=path
  stack : c.rsp=word v 4-8
  store : c.mem=memStore m (word v 4-8) pc
  transformer : word c.args 3=bx
  tokenizer : word c.args 5=bp
  steps : word c.args 12=word v 12
  seed : word c.args 13=word v 13
  packed : word c.args 14=pair
  controls : savedControls c.args=savedControls v
  df : c.args[22]=v[22]

abbrev packedOptions : BitVec 64 := 0x3f66666600000000

theorem transformerBlock (v : Regs) (m : KernelData) (outer : Frames)
    (topRead : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (temp : v[23].get 128=0) (file : Readable m (word v 4+40) 8) (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ w : Regs,
      (bodyAt 16 (b16 Img.place_main) v m outer).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image "build_transformer" w (memStore m (word v 4-8) Site.transformer.pc)
          (Site.transformer.frames outer)) ∧
      BuilderArgs v m Site.transformer.pc (word v 4+80) (memLoad m (word v 4+40) 64) (word v 4+80) (word v 5)
        packedOptions ⟨w,memStore m (word v 4-8) Site.transformer.pc⟩ ∧ w[39] = v[39] := by
  unfold word at topRead top file wr
  simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
  rw [b16_eval]; dsimp only
  rw [ite_eq_left topRead,ite_eq_left file,ite_eq_left wr,top,temp,pcs.1,Thread.transfer_call_fn]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem transformerCallMx (v : Regs) (m : KernelData) (outer : Frames)
    (topRead : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (temp : v[23].get 128=0) (file : Readable m (word v 4+40) 8) (wr : Writable Img.image.code m (word v 4-8) 8) :
    let sp := word v 4
    ∃ c, BuilderArgs v m Site.transformer.pc (sp+80) (memLoad m (sp+40) 64) (sp+80) (word v 5) packedOptions c ∧
      c.args[39] = v[39] ∧
      Entered .transformer (bodyAt 16 (b16 Img.place_main) v m outer) c outer 8 := by
  obtain ⟨w,step,shape,mx⟩ := transformerBlock v m outer topRead top temp file wr
  refine ⟨_,shape,mx,Entered.ofBlock step (by decide) ?_⟩
  unfold Call.ret; rw [shape.stack]
  exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr

theorem transformerCall (v : Regs) (m : KernelData) (outer : Frames)
    (topRead : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (temp : v[23].get 128=0) (file : Readable m (word v 4+40) 8) (wr : Writable Img.image.code m (word v 4-8) 8) :
    let sp := word v 4
    ∃ c, BuilderArgs v m Site.transformer.pc (sp+80) (memLoad m (sp+40) 64) (sp+80) (word v 5) packedOptions c ∧
      Entered .transformer (bodyAt 16 (b16 Img.place_main) v m outer) c outer 8 := by
  obtain ⟨c, args, _, entered⟩ := transformerCallMx v m outer topRead top temp file wr
  exact ⟨c, args, entered⟩

theorem tokenizerCall (v : Regs) (m : KernelData) (outer : Frames)
    (file : Readable m (word v 4+16) 8) (vocab : Readable m (word v 4+100) 4)
    (size : memLoad m (word v 4+100) 32=32000) (wr : Writable Img.image.code m (word v 4-8) 8) :
    let sp := word v 4
    ∃ c, BuilderArgs v m Site.tokenizer.pc (sp+368) (memLoad m (sp+16) 64) (word v 3) (sp+368) (word v 14) c ∧
      word c.args 2=32000 ∧ Entered .tokenizer (bodyAt 19 (b19 Img.place_main) v m outer) c outer 5 := by
  obtain ⟨w,step,args,rdx⟩ : ∃ w : Regs,
      (bodyAt 19 (b19 Img.place_main) v m outer).blockStep Img.image=.ofOption
        (Thread.enterFn Img.image "build_tokenizer" w (memStore m (word v 4-8) Site.tokenizer.pc)
          (Site.tokenizer.frames outer)) ∧
      BuilderArgs v m Site.tokenizer.pc (word v 4+368) (memLoad m (word v 4+16) 64) (word v 3)
        (word v 4+368) (word v 14) ⟨w,memStore m (word v 4-8) Site.tokenizer.pc⟩ ∧ word w 2=32000 := by
    unfold word at file vocab size wr
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b19_eval]; dsimp only
    rw [ite_eq_left file,ite_eq_left vocab,ite_eq_left wr,size,pcs.2,Thread.transfer_call_fn]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,args,rdx,Entered.ofBlock step (by decide) ?_⟩
  unfold Call.ret; rw [args.stack]
  exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr

/-- On the release configuration the signed step override leaves 512 intact.
    The first comparison tests positive steps and the second compares with seq_len. -/
theorem stepLimit (v : Regs) (m : KernelData) (outer : Frames) (steps : (word v 12).setWidth 32=512)
    (rd : Readable m (word v 4+104) 4) (seq : memLoad m (word v 4+104) 32=4096) :
    ∃ w, StepsLe Img.image 5 (bodyAt 17 (b17 Img.place_main) v m outer) (bodyAt 19 (b19 Img.place_main) w m outer) ∧
      Keep v w ∧ w[22]=v[22] ∧ w[39]=v[39] := by
  unfold word at rd steps seq
  obtain ⟨u,first,ax,regs,df,mx⟩ : ∃ u : Regs,
      (bodyAt 17 (b17 Img.place_main) v m outer).blockStep Img.image=.next (bodyAt 45 (b45 Img.place_main) u m outer) ∧
      (word u 0).setWidth 32=4096 ∧ Keep v u ∧ u[22]=v[22] ∧ u[39]=v[39] := by
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b17_eval,ite_eq_left rd,steps,seq,ite_eq_left (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  have count : (u[12].get 64).setWidth 32=512 := regs.2.2.2.1 ▸ steps
  unfold word at ax
  obtain ⟨w,last,saved,dir,ctrl⟩ : ∃ w : Regs,
      (bodyAt 45 (b45 Img.place_main) u m outer).blockStep Img.image=.next (bodyAt 19 (b19 Img.place_main) w m outer) ∧
      Keep u w ∧ w[22]=u[22] ∧ w[39]=u[39] := by
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b45_eval,count,ax,ite_eq_left (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  exact ⟨w,(StepsLe.blockAt lookup first (by decide : max 1 (counts 17).length≤3)).trans
    (StepsLe.blockAt lookup last (by decide : max 1 (counts 45).length≤2)),regs.trans saved,dir.trans df,ctrl.trans mx⟩

end ProvableZdr.Llama2c.Main.LegPlans
