import ProvableZdr.Llama2c.Main.Mode.Chat
import ProvableZdr.Llama2c.Main.LegPlans.Validate
import ProvableZdr.Llama2c.Main.LegPlans.Sampler
import ProvableZdr.Llama2c.Main.LegPlans.Cleanup

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

namespace Site
def label : Site → Nat
  | .transformer => 12 | .tokenizer => 17 | .sampler => 20 | .chat => 21
  | .freeSampler => 26 | .freeTokenizer => 28 | .freeTransformer => 29
noncomputable def body : Site → Body KernelData
  | .transformer => b12 Img.place_main | .tokenizer => b17 Img.place_main | .sampler => b20 Img.place_main
  | .chat => b21 Img.place_main | .freeSampler => b26 Img.place_main
  | .freeTokenizer => b28 Img.place_main | .freeTransformer => b29 Img.place_main
noncomputable abbrev start (s : Site) (v : Regs) (m : KernelData) (outer : Frames) := bodyAt s.label s.body v m outer
def cost : Site → Nat
  | .transformer => 26 | .tokenizer => 10 | .sampler => 6 | .chat => 79
  | .freeSampler => 3 | .freeTokenizer => 2 | .freeTransformer => 2
end Site

def Layout (s : Site) (v : Regs) (m : KernelData) : Prop :=
  let sp := word v 4
  let slot := Writable Img.image.code m (sp-8) 8
  match s with
  | .transformer => word v 13=1 ∧ Musl.Fmt.MxDefault (v[39].get 32) ∧
      Readable m (sp+4) 4 ∧ memLoad m (sp+4) 32=0 ∧ Readable m sp 4 ∧ memLoad m sp 32=0x3f666666 ∧
      Readable m 0x4137a0 4 ∧ memLoad m 0x4137a0 32=0x3f800000 ∧ Readable m (sp+40) 8 ∧ slot
  | .tokenizer => (word v 12).setWidth 32=512 ∧ Readable m (sp+104) 4 ∧ memLoad m (sp+104) 32=4096 ∧
      Readable m (sp+16) 8 ∧ Readable m (sp+100) 4 ∧ memLoad m (sp+100) 32=32000 ∧ slot
  | .sampler => Readable m (sp+100) 4 ∧ memLoad m (sp+100) 32=32000 ∧ word v 14=packedOptions ∧ word v 13=1 ∧
      (∀ k∈[72,64,48], Writable Img.image.code m (sp+BitVec.ofNat 64 k) (if k=48 then 4 else 8)) ∧ slot
  | .chat => ∃ mode, Mode.Inputs m sp mode ∧ Readable m sp 64 ∧ Writable Img.image.code m (sp+56) 8 ∧
      memLoad m (sp+24) 64=0 ∧ memLoad m (sp+32) 64=0 ∧ (word v 12).setWidth 32=512
  | .freeSampler => Readable m (sp+56) 8 ∧ slot
  | .freeTokenizer | .freeTransformer => slot

structure ChatArgs (v : Regs) (m : KernelData) (c : Call) : Prop where
  transformer : word c.args 7=word v 3
  tokenizer : word c.args 6=word v 5
  sampler : word c.args 2=word v 4+48
  user : word c.args 1=0
  system : word c.args 8=0
  limit : word c.args 9=512
  stack : c.rsp=word v 4-8
  read : Readable c.mem c.rsp 8
  probabilities : memLoad c.mem (word v 4+56) 64=word v 0
  writes : KeptBytes m c.mem (Mode.chatWrites (word v 4))
  saved : Mode.Saved v c.args (word v 0)
  df : c.args[22]=v[22]

def Arguments (s : Site) (v : Regs) (m : KernelData) (c : Call) : Prop :=
  let sp := word v 4
  match s with
  | .transformer => BuilderArgs v m s.pc (sp+80) (memLoad m (sp+40) 64) (sp+80) (word v 5) packedOptions c
  | .tokenizer => BuilderArgs v m s.pc (sp+368) (memLoad m (sp+16) 64) (word v 3) (sp+368) (word v 14) c ∧ word c.args 2=32000
  | .sampler => SamplerArgs v m c
  | .chat => ChatArgs v m c
  | .freeSampler => Cleanup.Args v m (memLoad m (sp+56) 64) s.pc c
  | .freeTokenizer => Cleanup.Args v m (word v 5) s.pc c
  | .freeTransformer => Cleanup.Args v m (word v 3) s.pc c

private theorem chatPlaced (c : Call) (outer : Frames) :
    Thread.enterFn Img.image "chat" c.args c.mem (Site.chat.frames outer)=
      some ((Mode.chatEntry c.args c.mem).withStack (Mode.chatFrames++outer)) := by
  rw [Thread.enterFn_of_func Mode.chatLookup,Thread.enter_of_func Mode.chatLookup]
  rfl

private theorem BuilderArgs.before {v w m pc obj path bx bp pair c}
    (a : BuilderArgs w m pc obj path bx bp pair c) (k : Keep v w) (dir : w[22]=v[22]) :
    BuilderArgs v m pc obj path bx bp pair c := by
  obtain ⟨_,sp,_,r12,r13,_,_,ctrl⟩ := k
  have stack : word w 4=word v 4 := congrArg (Value.get 64) sp
  refine ⟨a.obj,a.path,a.stack.trans (congrArg (·-8) stack),?_,a.transformer,a.tokenizer,
    a.steps.trans (congrArg (Value.get 64) r12),a.seed.trans (congrArg (Value.get 64) r13),a.packed,
    a.controls.trans ctrl,a.df.trans dir⟩
  rw [a.store,stack]

theorem seedBlock (v : Regs) (m : KernelData) (outer : Frames) (seed : word v 13=1) :
    ∃ u : Regs, (bodyAt 12 (b12 Img.place_main) v m outer).blockStep Img.image=
      .next (bodyAt 13 (b13 Img.place_main) u m outer) ∧ Keep v u ∧ u[39]=v[39] ∧ u[22]=v[22] := by
  unfold word at seed
  simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
  rw [b12_eval,seed,ite_eq_right (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- The four basic blocks taken by the parsed release arguments up to the
    CALL of build_transformer, with the actual intermediate registers. -/
def TransformerBlocks (v : Regs) (m : KernelData) (outer : Frames) (c : Call) : Prop :=
  ∃ u mid w, (bodyAt 12 (b12 Img.place_main) v m outer).blockStep Img.image =
      .next (bodyAt 13 (b13 Img.place_main) u m outer) ∧
    (bodyAt 13 (b13 Img.place_main) u m outer).blockStep Img.image =
      .next (bodyAt 14 (b14 Img.place_main) mid m outer) ∧
    (bodyAt 14 (b14 Img.place_main) mid m outer).blockStep Img.image =
      .next (bodyAt 16 (b16 Img.place_main) w m outer) ∧
    (bodyAt 16 (b16 Img.place_main) w m outer).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image Site.transformer.name c.args c.mem (Site.transformer.frames outer))

/-- From the parsed seed test through the CALL, all 26 instructions execute in main. -/
theorem prepareTransformerBlocks (v : Regs) (m : KernelData) (outer : Frames) (h : Layout .transformer v m) :
    ∃ c, Arguments .transformer v m c ∧ c.ret=Site.transformer.pc ∧
      c.args[39].get 32 = v[39].get 32 ∧
      TransformerBlocks v m outer c := by
  obtain ⟨seed,mx,rdt,t,rdp,p,rd1,one,rdFile,wr⟩ := h
  obtain ⟨u,seedStep,keep,keptMx,keptDf⟩ := seedBlock v m outer seed
  have sp : word u 4=word v 4 := congrArg (Value.get 64) keep.2.1
  obtain ⟨mid,w,low,high,keep',zero,checkedMx,df⟩ := validateBlocks u m outer (keptMx ▸ mx)
    (sp ▸ rdt) (sp ▸ t) (sp ▸ rdp) (sp ▸ p) rd1 one
  have held := keep.trans keep'
  have sw : word w 4=word v 4 := congrArg (Value.get 64) held.2.1
  obtain ⟨values,block,args,callMx⟩ := transformerBlock w m outer (sw ▸ rdp) (sw ▸ p) zero (sw ▸ rdFile) (sw ▸ wr)
  let c : Call := ⟨values,memStore m (word w 4-8) Site.transformer.pc⟩
  have returnWord : c.ret=Site.transformer.pc := by
    unfold Call.ret
    rw [args.stack]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ (sw ▸ wr)
  have lifted : BuilderArgs v m Site.transformer.pc (word w 4+80)
      (memLoad m (word w 4+40) 64) (word w 4+80) (word w 5) packedOptions c :=
    args.before held (df.trans keptDf)
  have bp : word w 5=word v 5 := congrArg (Value.get 64) held.2.2.1
  rw [sw,bp] at lifted
  refine ⟨c,lifted,returnWord,?_,u,mid,w,seedStep,low,high,block⟩
  change values[39].get 32 = v[39].get 32
  rw [callMx,checkedMx,keptMx]

theorem prepareTransformerMx (v : Regs) (m : KernelData) (outer : Frames) (h : Layout .transformer v m) :
    ∃ c, Arguments .transformer v m c ∧ c.ret=Site.transformer.pc ∧
      c.args[39].get 32 = v[39].get 32 ∧
      ∀ t, Thread.enterFn Img.image Site.transformer.name c.args c.mem (Site.transformer.frames outer)=some t →
        ScopedLe Img.image ["main"] 26 (Site.transformer.start v m outer) t := by
  obtain ⟨c,args,ret,mx,u,mid,w,seed,low,high,call⟩ := prepareTransformerBlocks v m outer h
  refine ⟨c,args,ret,mx,fun t hit => ?_⟩
  rw [hit] at call
  exact (((ScopedLe.block lookup seed (by decide : max 1 (counts 12).length ≤ 2) (by decide : "main" ∈ ["main"])).trans
    (ScopedLe.block lookup low (by decide : max 1 (counts 13).length ≤ 14) (by decide : "main" ∈ ["main"]))).trans
    (ScopedLe.block lookup high (by decide : max 1 (counts 14).length ≤ 2) (by decide : "main" ∈ ["main"]))).trans
    (ScopedLe.block lookup call (by decide : max 1 (counts 16).length ≤ 8) (by decide : "main" ∈ ["main"]))

theorem prepareTransformer (v : Regs) (m : KernelData) (outer : Frames) (h : Layout .transformer v m) :
    ∃ c, Arguments .transformer v m c ∧ c.ret=Site.transformer.pc ∧
      ∀ t, Thread.enterFn Img.image Site.transformer.name c.args c.mem (Site.transformer.frames outer)=some t →
        ScopedLe Img.image ["main"] 26 (Site.transformer.start v m outer) t := by
  obtain ⟨c, args, ret, _, path⟩ := prepareTransformerMx v m outer h
  exact ⟨c, args, ret, path⟩

/-- Execute the instructions between consecutive contracted calls. The
    precondition refers only to the current machine registers and layout. -/
theorem prepare (s : Site) (v : Regs) (m : KernelData) (outer : Frames) (h : Layout s v m) :
    ∃ c, Arguments s v m c ∧ Entered s (s.start v m outer) c outer s.cost := by
  cases s with
  | transformer =>
    obtain ⟨c,args,ret,run⟩ := prepareTransformer v m outer h
    exact ⟨c,args,⟨fun t hit => (run t hit).steps,ret⟩⟩
  | tokenizer =>
    obtain ⟨steps,rd,seq,file,vocab,size,wr⟩ := h
    obtain ⟨w,run,keep,df,_⟩ := stepLimit v m outer steps rd seq
    have stack : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
    obtain ⟨c,args,rdx,call⟩ := tokenizerCall w m outer (stack ▸ file) (stack ▸ vocab) (stack ▸ size) (stack ▸ wr)
    have lifted := args.before keep df
    have bx : word w 3=word v 3 := congrArg (Value.get 64) keep.1
    have r14 : word w 14=word v 14 := congrArg (Value.get 64) keep.2.2.2.2.2.1
    rw [stack,bx,r14] at lifted
    exact ⟨c,⟨lifted,rdx⟩,call.prepend run⟩
  | sampler => obtain ⟨rd,vocab,pair,seed,ws,slot⟩ := h; exact samplerCall v m outer rd vocab pair seed ws slot
  | chat =>
    obtain ⟨mode,inputs,locals,wr,user,system,steps⟩ := h
    obtain ⟨a,n,run,bx,bp,sampler,usr,sys,limit,sp,pc,rd,prob,frame,saved⟩ :=
      Mode.enterChatSaved v m inputs locals wr user system steps outer
    have df := Basic.Direction.steps Basic.Direction.frozen lookup (b:=21) rfl run
    exact ⟨⟨a,n⟩,⟨bx,bp,sampler,usr,sys,limit,sp,rd,prob,frame,saved,df⟩,
      ⟨fun t place => Option.some.inj (place.symm.trans (chatPlaced ⟨a,n⟩ outer)) ▸ run,pc⟩⟩
  | freeSampler => exact Cleanup.samplerCall v m outer h.1 h.2
  | freeTokenizer => exact Cleanup.call .tokenizer v m outer h
  | freeTransformer => exact Cleanup.call .transformer v m outer h

end ProvableZdr.Llama2c.Main.LegPlans
