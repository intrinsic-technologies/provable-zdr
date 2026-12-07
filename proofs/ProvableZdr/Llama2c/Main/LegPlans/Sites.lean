import ProvableZdr.Llama2c.Main.Mode.Chat
import ProvableZdr.Llama2c.Calls.Segments
import ProvableZdr.Llama2c.Img.Evals5

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

abbrev Out := Output Value KernelData Reg.count
abbrev Frames := List (Frame KernelData)
abbrev bodyAt (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (frames : Frames) :=
  (block i body v m).withStack frames

inductive Site where
  | transformer | tokenizer | sampler | chat | freeSampler | freeTokenizer | freeTransformer
  deriving DecidableEq

namespace Site
def name : Site → Sym
  | .transformer => "build_transformer" | .tokenizer => "build_tokenizer" | .sampler => "malloc"
  | .chat => "chat" | .freeSampler => "free" | .freeTokenizer => "free_tokenizer" | .freeTransformer => "free_transformer"

def resume : Site → Nat
  | .transformer => 17 | .tokenizer => 20 | .sampler => 21 | .chat => 26
  | .freeSampler => 28 | .freeTokenizer => 29 | .freeTransformer => 30

noncomputable def afterBody : Site → Body KernelData
  | .transformer => b17 Img.place_main | .tokenizer => b20 Img.place_main | .sampler => b21 Img.place_main
  | .chat => b26 Img.place_main | .freeSampler => b28 Img.place_main
  | .freeTokenizer => b29 Img.place_main | .freeTransformer => b30 Img.place_main

def pc : Site → BitVec 64
  | .transformer => 0x4011f7 | .tokenizer => 0x401220 | .sampler => 0x401240 | .chat => 0x401293
  | .freeSampler => 0x40129d | .freeTokenizer => 0x4012a5 | .freeTransformer => 0x4012ad

def frames (s : Site) (outer : Frames) : Frames := .call "main" s.resume (some ⟨64,s.pc⟩)::outer
noncomputable abbrev back (s : Site) (o : Out) (outer : Frames) := bodyAt s.resume s.afterBody o.values o.store outer

theorem ret {s : Site} {outer : Frames} {o : Out} (tag : o.tag=some ⟨64,s.pc⟩) :
    Thread.ret Img.image (s.frames outer) o=.next (s.back o outer) := by
  have dest : (ir Img.place_main).blocks s.resume=some s.afterBody := by cases s <;> rfl
  rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup,dest]
  rfl
end Site

/-- The called state and its arguments both come from the linked machine CALL.
    The return word refers to the concrete main continuation on this stack. -/
structure Entered (s : Site) (before : Thread KernelData) (c : Call) (outer : Frames) (n : Nat) : Prop where
  path : ∀ t, Thread.enterFn Img.image s.name c.args c.mem (s.frames outer)=some t →
    StepsLe Img.image n before t
  returnWord : c.ret=s.pc

theorem Entered.ofBlock {s : Site} {i n : Nat} {body : Body KernelData} {v m outer c}
    (step : (bodyAt i body v m outer).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image s.name c.args c.mem (s.frames outer)))
    (count : max 1 (counts i).length ≤ n) (wordAt : c.ret=s.pc) :
    Entered s (bodyAt i body v m outer) c outer n := by
  refine ⟨fun t placed => ?_,wordAt⟩
  rw [placed] at step
  exact StepsLe.blockAt lookup step count

theorem Entered.prepend {s : Site} {before mid c outer n k}
    (run : StepsLe Img.image k before mid) (call : Entered s mid c outer n) :
    Entered s before c outer (k+n) :=
  ⟨fun t placed => run.trans (call.path t placed),call.returnWord⟩

/-- Run one admitted callee, check its hardware return, and retain the precise
    replies on normal return, exit and store fault. -/
theorem atCall {K : Knows} {L : Lifting Img.image K} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {s : Site} {T : CallsSpec true} {outer : Frames}
    {before c n lim b acc tid} (entered : Entered s before c outer n)
    (locality : ExpiryLocalImage Img.image → ExpiryLocal Img.image.code before.cursor.body)
    (sat : SatisfiesCalls Img.image s.name T) (x : T.Ctx) (size : T.size x≤lim)
    (pre : T.pre x c.args c.mem) (active : CallsTaskEntry before.cursor.store tid)
    (next : ∀ o rs, T.post x o rs → CallsTaskEntry o.store tid → c.Returns o ∧
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (s.back o outer))
    (stop : ∀ u rs, Calls.Stopped Img.image tid u → T.exit x tid u rs → Q (acc++callsObserved obs rs) u)
    (fault : ∀ u rs, T.StoreFaultEvidence K Img.image tid u → T.fault K x tid u rs → Q (acc++callsObserved obs rs) u) :
    CallsSegment L tid obs Q (n+callsBudget Img.image s.name T lim+(b+1)) acc before := by
  obtain ⟨t,found,run⟩ := Calls.budget sat lim x _ _ size pre (s.frames outer)
  obtain ⟨j,cost,path⟩ := entered.path t found
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  have task : CallsTaskEntry c.mem tid := by
    rw [←store,stepsN_store path]
    exact active.of_tasks rfl rfl
  have cont := Calls.resumeOrStop (run K L tid task.current task.alone α obs acc) (store ▸ task) (b:=b)
    (fun o rs post active => by
      obtain ⟨abi,game⟩ := next o rs post active
      exact ⟨_,Site.ret (abi.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) entered.returnWord)),game⟩)
    stop fault
  exact (CallsInvariant.steps locality path cont).mono (by omega)

end ProvableZdr.Llama2c.Main.LegPlans
