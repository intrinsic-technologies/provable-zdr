import ProvableZdr.Llama2c.Main.Cleanup.DestructorProgram
import ProvableZdr.Llama2c.Main.BuildTransformer.Running

namespace ProvableZdr.Llama2c.Main.Cleanup.Cleanup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs

set_option maxRecDepth 18000

private theorem stackOk (k : LegPlans.Cleanup) : Img.instrs.lifting.StackOk k.site.name (k.site.frames []) := by
  have mainEntry : Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases k with
  | sampler => exact ⟨_,(show Img.image.entry "free"=some ⟨Img.Fn.free.fn,Img.place_free⟩ from rfl),
      .call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩
  | tokenizer => exact ⟨_,(show Img.image.entry "free_tokenizer"=some ⟨Img.Fn.free_tokenizer.fn,Img.place_free_tokenizer⟩ from rfl),
      .call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩
  | transformer => exact ⟨_,(show Img.image.entry "free_transformer"=some ⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩ from rfl),
      .call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- Re-enter the native destructor with the actual guarded main continuation. -/
theorem nativeEntry (k : LegPlans.Cleanup) {l s} (here : Here carry l (target k) s) :
    let c : Call := ⟨argsOf (ThreadContext.capture s),s.external⟩
    let x := launchThread Img.image s l.tid (some (after k c))
    Agrees Img.instrs.lifting x ∧ Running x l.tid (after k c) ∧ OnlyTask s l.tid := by
  intro c x
  have good : Img.instrs.lifting.StackOk (target k).block.1 (k.site.frames []) := by
    rw [show (target k).block.1=k.site.name by cases k <;> rfl]; exact stackOk k
  obtain ⟨t,placed,ag,run,alone⟩ := enterCut here Img.instrs (k.site.frames []) good
    (by intro r member; cases k <;> simp [LegPlans.Site.frames] at member)
  have initial : Thread.enter Img.image (target k).block.1 (target k).block.2 c.args c.mem (k.site.frames [])=
      some (after k c) := by
    cases k with
    | sampler => exact Thread.enter_of_blocks (b:=0) (body:=Img.Fn.free.b0 Img.place_free) (show Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) from rfl) rfl _ _ _
    | tokenizer => exact Thread.enter_of_blocks (b:=0) (body:=Img.Fn.free_tokenizer.b0 Img.place_free_tokenizer) (show Img.image.func "free_tokenizer"=some (Img.Fn.free_tokenizer.ir Img.place_free_tokenizer) from rfl) rfl _ _ _
    | transformer => exact Thread.enter_of_blocks (b:=0) (body:=Img.Fn.free_transformer.b0 Img.place_free_transformer) (show Img.image.func "free_transformer"=some (Img.Fn.free_transformer.ir Img.place_free_transformer) from rfl) rfl _ _ _
  cases Option.some.inj (initial.symm.trans placed)
  exact ⟨ag,run,alone⟩

/-- These registers are live at main block 28 following the sampler's RET. -/
theorem samplerBackRegisters {x tid o} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (LegPlans.Site.freeSampler.back o [])) :
    reg x.machine .rsp=word o.values 4 ∧ reg x.machine .rbx=word o.values 3 ∧ reg x.machine .rbp=word o.values 5 ∧
    word (argsOf (ThreadContext.capture x.machine)) 53=word o.values 53 ∧
    (argsOf (ThreadContext.capture x.machine))[22]=o.values[22] ∧
    x.machine.RIP=Cut.samplerFreed.pc ∧ x.machine.external=o.store := by
  have at_ := (runningAt ag run).2
  have live : ∀ i ∈ ([3,4,5,22,53] : List Nat), (i,i)∈entryMap (Img.Fn.main.live 28) := by decide +kernel
  have val (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,5,22,53] : List Nat)) :
      (argsOf (ThreadContext.capture x.machine))[i]=o.values[i] := by
    rw [argsOf_get,Reg.ofContext_capture]
    exact (at_.at_knows i i (live i member)).2.symm
  have get (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,5,22,53] : List Nat)) :
      word (argsOf (ThreadContext.capture x.machine)) i hi=word o.values i hi := congrArg (Value.get 64) (val i hi member)
  refine ⟨(argsOf_get64 _ 4 (by decide)).symm.trans (get 4 (by decide) (by decide)),
    (argsOf_get64 _ 3 (by decide)).symm.trans (get 3 (by decide) (by decide)),
    (argsOf_get64 _ 5 (by decide)).symm.trans (get 5 (by decide) (by decide)),
    get 53 (by decide) (by decide),val 22 (by decide) (by decide),?_,(runningAt ag run).1.symm⟩
  obtain ⟨e,entry,pc⟩ := at_.rip
  have mainEntry : Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases Option.some.inj (mainEntry.symm.trans entry)
  exact pc

end ProvableZdr.Llama2c.Main.Cleanup.Cleanup
