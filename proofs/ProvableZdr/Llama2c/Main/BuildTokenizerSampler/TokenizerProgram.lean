import ProvableZdr.Llama2c.Main.LegPlans.Builders
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.BuilderExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerEndpoint
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainExpiry
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86.UserProcess X86Proofs.CFG X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
open Img.Fn.main
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

noncomputable abbrev tokenizerSource (g : KernelState) := LegPlans.bodyAt 17 (b17 Img.place_main) (argsOf (Machine.ThreadContext.capture g)) g.external []
noncomputable abbrev tokenizerTarget (c : Call) := Llama2c.BuildTokenizer.Build.block 0 Img.Fn.build_tokenizer.b0 c.args c.mem (LegPlans.Site.tokenizer.frames [])

def TokenizerLayout (v : Regs) (m : KernelData) : Prop :=
  (word v 12).setWidth 32=512 ∧ Readable m (word v 4+104) 4 ∧ memLoad m (word v 4+104) 32=4096 ∧
    Readable m (word v 4+16) 8 ∧ Readable m (word v 4+100) 4 ∧ memLoad m (word v 4+100) 32=32000 ∧
    Writable Img.image.code m (word v 4-8) 8

def TokenizerArguments (v : Regs) (m : KernelData) (c : Call) : Prop :=
  LegPlans.BuilderArgs v m LegPlans.Site.tokenizer.pc (word v 4+368) (memLoad m (word v 4+16) 64)
    (word v 3) (word v 4+368) (word v 14) c ∧ word c.args 2=32000

theorem tokenizerBlocks {v m outer} (steps : (word v 12).setWidth 32=512)
    (read : Readable m (word v 4+104) 4) (seq : memLoad m (word v 4+104) 32=4096) :
    ∃ a b, StepsN Img.image 3 (LegPlans.bodyAt 17 (b17 Img.place_main) v m outer) (LegPlans.bodyAt 45 (b45 Img.place_main) a m outer) ∧
      StepsN Img.image 2 (LegPlans.bodyAt 45 (b45 Img.place_main) a m outer) (LegPlans.bodyAt 19 (b19 Img.place_main) b m outer) := by
  unfold word at read steps seq
  obtain ⟨a,first,ax,saved⟩ : ∃ a : Regs,
      (LegPlans.bodyAt 17 (b17 Img.place_main) v m outer).blockStep Img.image=.next (LegPlans.bodyAt 45 (b45 Img.place_main) a m outer) ∧
      (a[0].get 64).setWidth 32=4096 ∧ (a[12].get 64).setWidth 32=512 := by
    simp only [LegPlans.bodyAt,block,Thread.withStack,Thread.blockStep_enter Main.lookup]
    rw [b17_eval,ite_eq_left read,steps,seq,ite_eq_left (by decide),Thread.transfer_jump_local,Thread.enter_of_func Main.lookup]
    exact ⟨_,rfl,rfl,steps⟩
  obtain ⟨b,last⟩ : ∃ b : Regs, (LegPlans.bodyAt 45 (b45 Img.place_main) a m outer).blockStep Img.image=
      .next (LegPlans.bodyAt 19 (b19 Img.place_main) b m outer) := by
    simp only [LegPlans.bodyAt,block,Thread.withStack,Thread.blockStep_enter Main.lookup]
    rw [b45_eval,saved,ax,ite_eq_left (by decide),Thread.transfer_jump_local,Thread.enter_of_func Main.lookup]
    exact ⟨_,rfl⟩
  exact ⟨a,b,StepsN.of_blockStep (F:=ir Img.place_main) Main.lookup first,StepsN.of_blockStep (F:=ir Img.place_main) Main.lookup last⟩


theorem tokenizerInside {v m outer n u} (layout : TokenizerLayout v m)
    (path : StepsN Img.image n (LegPlans.bodyAt 17 (b17 Img.place_main) v m outer) u) (short : n<10)
    (apart : Basic.Space.FilesApart m) :
    u.fn="main" ∧ Files m u.cursor.store ∧ ExpiryLocal Img.code u.cursor.body := by
  have init : Files m m := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨a,b,first,last⟩ := tokenizerBlocks (outer:=outer) layout.1 layout.2.1 layout.2.2.1
  have guards := builderBlocksLocal Img.place_main Img.code
  by_cases early : n<3
  · have f := insideBlock path Main.lookup (by change 0+n<3; omega) builderBodies.2.1 init
    exact ⟨f.1,f.2,(localInsideBlock path Main.lookup (by change 0+n<3; omega) guards.1).2.2.2⟩
  have mid := Musl.Fmt.Scan.stepsPrefix' first path (by omega)
  by_cases test : n<5
  · have f := insideBlock mid Main.lookup (by change 0+(n-3)<2; omega) builderBodies.2.2.1 init
    exact ⟨f.1,f.2,(localInsideBlock mid Main.lookup (by change 0+(n-3)<2; omega) guards.2.1).2.2.2⟩
  have fin := Musl.Fmt.Scan.stepsPrefix' last mid (by omega)
  have f := insideBlock fin Main.lookup (by change 0+(n-3-2)<5; omega) builderBodies.2.2.2 init
  exact ⟨f.1,f.2,(localInsideBlock fin Main.lookup (by change 0+(n-3-2)<5; omega) guards.2.2.1).2.2.2⟩

private theorem tokenizerCallFromLayout {v m} (layout : TokenizerLayout v m) :
    ∃ c, TokenizerArguments v m c ∧
      LegPlans.Entered .tokenizer (LegPlans.bodyAt 17 (b17 Img.place_main) v m []) c [] 10 := by
  have ⟨steps,rd,seq,file,vocab,size,wr⟩ := layout
  obtain ⟨w,test,keep,df,_⟩ := LegPlans.stepLimit v m [] steps rd seq
  have sp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  have bx : word w 3=word v 3 := congrArg (Value.get 64) keep.1
  have r14 : word w 14=word v 14 := congrArg (Value.get 64) keep.2.2.2.2.2.1
  obtain ⟨c,args,rdx,call⟩ := LegPlans.tokenizerCall w m [] (by rw [sp]; exact file) (by rw [sp]; exact vocab)
    (by rw [sp]; exact size) (by rw [sp]; exact wr)
  have actual : TokenizerArguments v m c := by
    refine ⟨⟨?_,?_,?_,?_,args.transformer.trans bx,?_,?_,?_,args.packed.trans r14,?_,args.df.trans df⟩,rdx⟩
    · rw [←sp]; exact args.obj
    · rw [←sp]; exact args.path
    · rw [←sp]; exact args.stack
    · rw [←sp]; exact args.store
    · rw [←sp]; exact args.tokenizer
    · exact args.steps.trans (congrArg (Value.get 64) keep.2.2.2.1)
    · exact args.seed.trans (congrArg (Value.get 64) keep.2.2.2.2.1)
    · exact args.controls.trans keep.2.2.2.2.2.2.2
  exact ⟨c,actual,call.prepend test⟩

private theorem tokenizerPlaced (c : Call) :
    Thread.enterFn Img.image LegPlans.Site.tokenizer.name c.args c.mem (LegPlans.Site.tokenizer.frames []) =
      some (tokenizerTarget c) := by
  change Thread.enterFn Img.image "build_tokenizer" _ _ _=_
  rw [Thread.enterFn_of_func Llama2c.BuildTokenizer.Build.lookup,Thread.enter_of_func Llama2c.BuildTokenizer.Build.lookup]
  rfl

private theorem tokenizerCount {v m c j} (layout : TokenizerLayout v m) (apart : Basic.Space.FilesApart m)
    (path : StepsN Img.image j (LegPlans.bodyAt 17 (b17 Img.place_main) v m []) (tokenizerTarget c))
    (le : j≤10) : j=10 := by
  by_cases same : j=10
  · exact same
  have inner := tokenizerInside (v:=v) (m:=m) (outer:=[]) layout path (by omega) apart
  exact ((by decide : "build_tokenizer"≠"main") inner.1).elim

theorem tokenizerProgram {g} (layout : TokenizerLayout (argsOf (Machine.ThreadContext.capture g)) g.external)
    (apart : Basic.Space.FilesApart g.external) :
    ∃ c, TokenizerArguments (argsOf (Machine.ThreadContext.capture g)) g.external c ∧ c.ret=0x401220 ∧
      StepsN Img.image 10 (tokenizerSource g) (tokenizerTarget c) := by
  obtain ⟨c,args,call⟩ := tokenizerCallFromLayout layout
  obtain ⟨j,le,path⟩ := call.path (tokenizerTarget c) (tokenizerPlaced c)
  have count := tokenizerCount layout apart path le
  exact ⟨c,args,call.returnWord,count ▸ path⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
