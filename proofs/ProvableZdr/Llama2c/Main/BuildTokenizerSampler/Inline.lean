import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Thread
import ProvableZdr.Llama2c.Main.LegPlans.Prepare
import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import ProvableZdr.Llama2c.ChatLoop.Alloc.Site
import ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The three hardware CALLs in main before and including entry to chat. -/
inductive Inline where
  | tokenizer | sampler | mode

def Inline.site : Inline → LegPlans.Site
  | .tokenizer => .tokenizer | .sampler => .sampler | .mode => .chat

def Inline.pc : Inline → BitVec 64
  | .tokenizer => 0x4041e0 | .sampler => 0x40639d | .mode => 0x405500

noncomputable def Inline.entry (i : Inline) (c : Call) (outer : LegPlans.Frames) : Thread KernelData :=
  let frames := i.site.frames outer
  match i with
  | .tokenizer => Llama2c.BuildTokenizer.Build.block 0 Img.Fn.build_tokenizer.b0 c.args c.mem frames
  | .sampler => ⟨"malloc",0,0,⟨c.args,Img.Fn.malloc.b0 Img.place_malloc,c.mem⟩,frames⟩
  | .mode => ChatLoop.Alloc.start c frames

theorem Inline.placed (i : Inline) (c : Call) (outer : LegPlans.Frames) :
    Thread.enterFn Img.image i.site.name c.args c.mem (i.site.frames outer) = some (i.entry c outer) := by
  cases i with
  | tokenizer =>
    change Thread.enterFn Img.image "build_tokenizer" c.args c.mem _ = _
    rw [Thread.enterFn_of_func Llama2c.BuildTokenizer.Build.lookup, Thread.enter_of_func Llama2c.BuildTokenizer.Build.lookup]; rfl
  | sampler =>
    have lookup : Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) :=
      Musl.Stdio.FileHeap.publicLookup false
    change Thread.enterFn Img.image "malloc" c.args c.mem _ = _
    rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]; rfl
  | mode => exact ChatLoop.Alloc.startEntry ..

/-- The path and call context are chosen before the processor inputs. Each sequence
of those inputs reaches the same lifted arguments and store at its own physical state. -/
structure InlinePath (i : Inline) (tid : Tid) (x : VMState) (v : Regs) (m : KernelData)
    (outer : LegPlans.Frames) (c : Call) : Prop where
  args : LegPlans.Arguments i.site v m c
  ret : c.ret = i.site.pc
  steps : StepsLe Img.image i.site.cost (i.site.start v m outer) (i.entry c outer)
  physical : ∃ n ≤ i.site.cost, ∀ inputs : Nat → StepInputs, ∃ y,
    LinuxUserPrelude.run Machine.Profile.platform x.machine (fun j => .run (inputs j)) n =
      .next y.machine [] ∧ AtThread tid y (i.entry c outer) ∧ c.mem = y.machine.external

theorem inlinePath (i : Inline) {tid x v m outer}
    (start : AtThread tid x (i.site.start v m outer)) (layout : LegPlans.Layout i.site v m) :
    ∃ c, InlinePath i tid x v m outer c := by
  obtain ⟨c, args, call⟩ := LegPlans.prepare i.site v m outer layout
  obtain ⟨n, bound, path⟩ := call.path _ (i.placed c outer)
  refine ⟨c, args, call.returnWord, ⟨n,bound,path⟩, n,bound,?_⟩
  intro inputs
  obtain ⟨y,run,active,agrees⟩ := path.run_prelude Img.instrs start.agrees start.running inputs
  have here : AtThread tid y (i.entry c outer) := ⟨agrees,active⟩
  exact ⟨y,run,here,by cases i <;> exact here.relation.store⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
