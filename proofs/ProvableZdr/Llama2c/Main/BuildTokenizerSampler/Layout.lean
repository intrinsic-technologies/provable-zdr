import ProvableZdr.Llama2c.Main.Argv.Run
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Inline
import ProvableZdr.Llama2c.ChatLoop.Activation.Vocabulary

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c.Calls Llama2c.BuildTokenizer

/-- L's stack window at main, indexed by the store at the cut. -/
abbrev MainWindow (caller : Call) (m : KernelData) := Window m caller.rsp 32712 56

theorem localAddress (caller : Call) (k : Nat) (fits : k ≤ 968) :
    Argv.sp caller + BitVec.ofNat 64 k = caller.rsp - BitVec.ofNat 64 (968-k) := by
  rw [←BitVec.ofNat_sub_ofNat_of_le 968 k (by omega) fits]
  unfold Argv.sp; bv_omega

theorem localRead {caller m} (w : MainWindow caller m) (k n : Nat) (fits : k+n ≤ 968) :
    Readable m (Argv.sp caller + BitVec.ofNat 64 k) n := by
  rw [localAddress caller k (by omega)]
  exact w.readAt (by omega) (by omega)

theorem localWrite {caller m} (w : MainWindow caller m) (k n : Nat) (fits : k+n ≤ 968) :
    Writable Img.code m (Argv.sp caller + BitVec.ofNat 64 k) n := by
  rw [localAddress caller k (by omega)]
  exact w.writeAt (by omega) (by omega)

theorem pushAddress (caller : Call) : Argv.sp caller - 8 = caller.rsp - 976 := by
  unfold Argv.sp; bv_omega

/-- The live main registers after the transformer returned to its caller. -/
structure BuilderBack (caller : Call) (v : Regs) : Prop where
  sp : word v 4 = Argv.sp caller
  steps : word v 12 = 512
  seed : word v 13 = 1
  pair : word v 14 = LegPlans.packedOptions
  transformer : word v 3 = Argv.sp caller + 80

theorem transformerBack {caller v m c o} (parsed : Argv.At caller 5 v m)
    (args : LegPlans.Arguments .transformer v m c) (returned : c.Returns o) :
    BuilderBack caller o.values := by
  obtain ⟨_,sp,bx,_,steps,seed,pair,_,_⟩ := returned
  have a : LegPlans.BuilderArgs .. := args
  exact ⟨by rw [sp,a.stack,BitVec.sub_add_cancel,parsed.cursor.stack],
    steps.trans (a.steps.trans parsed.cursor.steps),seed.trans (a.seed.trans parsed.cursor.seed),
    pair.trans a.packed,by rw [bx,a.transformer,parsed.cursor.stack]⟩

theorem tokenizerEnter {caller tid x v m outer} (regs : BuilderBack caller v)
    (launchWindow : MainWindow caller m)
    (sequence : memLoad m (Argv.sp caller + 104) 32 = 4096)
    (vocabulary : memLoad m (Argv.sp caller + 100) 32 = 32000)
    (atMain : AtThread tid x (LegPlans.Site.tokenizer.start v m outer)) :
    ∃ c, InlinePath .tokenizer tid x v m outer c := by
  apply inlinePath _ atMain
  change LegPlans.Layout .tokenizer v m
  refine ⟨by rw [regs.steps]; rfl,regs.sp ▸ localRead launchWindow 104 4 (by decide),
    regs.sp ▸ sequence,regs.sp ▸ localRead launchWindow 16 8 (by decide),
    regs.sp ▸ localRead launchWindow 100 4 (by decide),regs.sp ▸ vocabulary,?_⟩
  rw [regs.sp,pushAddress]; exact launchWindow.writeAt (by decide) (by decide)

/-- B4's public normal return identifies the tokenizer object, the live table and
all 32,000 strings in the same heap used by the returned FILE invariant. -/
theorem tokenizerBack {caller v m tid x outer c p o rs}
    (before : BuilderBack caller v) (entered : InlinePath .tokenizer tid x v m outer c)
    (site : p.outer = c) (returned : Build.Returned p o rs) :
    BuilderBack caller o.values ∧ word o.values 5 = Argv.sp caller + 368 ∧
    ∃ tables heap, Mallocng.HeapInv p.env o.store heap ∧
      ChatLoop.Activation.Vocabulary o.store heap (word o.values 5) tables ∧
      Musl.Stdio.StdioInv p.session (Musl.Stdio.FileHeap.owns heap) [] p.phase o.store := by
  obtain ⟨abi,_,_,_,t,H,inv,_,records,object,stdio⟩ := returned
  rw [site] at abi object
  obtain ⟨args,_⟩ := entered.args
  obtain ⟨_,sp,bx,bp,steps,seed,pair,_,_⟩ := abi
  have obj := bp.trans (args.tokenizer.trans (congrArg (·+368) before.sp))
  have same : word o.values 5 = word c.args 7 := bp.trans (args.tokenizer.trans args.obj.symm)
  exact ⟨⟨by rw [sp,args.stack,BitVec.sub_add_cancel,before.sp],
    steps.trans (args.steps.trans before.steps),seed.trans (args.seed.trans before.seed),
    pair.trans (args.packed.trans before.pair),bx.trans (args.transformer.trans before.transformer)⟩,
    obj,t,H,inv,same ▸ ChatLoop.Activation.Vocabulary.ofBuild object records,stdio⟩

theorem samplerEnter {caller tid x v m outer} (regs : BuilderBack caller v)
    (launchWindow : MainWindow caller m) (vocabulary : memLoad m (Argv.sp caller + 100) 32 = 32000)
    (atMain : AtThread tid x (LegPlans.Site.sampler.start v m outer)) :
    ∃ c, InlinePath .sampler tid x v m outer c := by
  apply inlinePath _ atMain
  refine ⟨regs.sp ▸ localRead launchWindow 100 4 (by decide),regs.sp ▸ vocabulary,
    regs.pair,regs.seed,?_,?_⟩
  · intro k member
    rw [regs.sp]; apply localWrite launchWindow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> decide
  · rw [regs.sp,pushAddress]; exact launchWindow.writeAt (by decide) (by decide)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
