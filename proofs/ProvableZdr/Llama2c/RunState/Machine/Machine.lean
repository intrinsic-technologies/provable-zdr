import ProvableZdr.Llama2c.RunState.Machine.Entry
import ProvableZdr.Llama2c.Main.LegPlans.Sites
import ProvableZdr.Llama2c.Main.BuildTransformer.Running

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Llama2c.Main

set_option maxRecDepth 18000

noncomputable abbrev entryThread (s : KernelState) :=
  block 0 (Img.Fn.malloc_run_state.b0 Img.place_malloc_run_state) (callAt s).args s.external (LegPlans.Site.transformer.frames [])

theorem machineEntry {l s} (here : Here carry l .state s) :
    let t := entryThread s
    let x := launchThread Img.image s l.tid (some t)
    Agrees Img.instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask s l.tid := by
  intro t x
  have good : Img.instrs.lifting.StackOk Cut.state.block.1 (LegPlans.Site.transformer.frames []) := by
    exact ⟨_,(show Img.image.entry "malloc_run_state"=some ⟨Img.Fn.malloc_run_state.fn,Img.place_malloc_run_state⟩ from rfl),
      .call (show Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ from rfl)
        rfl (by decide +kernel) (.nil (by decide +kernel))⟩
  obtain ⟨u,placed,ag,run,alone⟩ := enterCut here Img.instrs (LegPlans.Site.transformer.frames []) good
    (by intro r mem; simp [LegPlans.Site.frames] at mem)
  have admitted : Thread.enter Img.image Cut.state.block.1 Cut.state.block.2 (callAt s).args s.external
      (LegPlans.Site.transformer.frames [])=some t :=
    Thread.enter_of_blocks (b:=0) lookup (show (Img.Fn.malloc_run_state.ir Img.place_malloc_run_state).blocks 0=
      some (Img.Fn.malloc_run_state.b0 Img.place_malloc_run_state) from rfl) _ _ _
  cases Option.some.inj (placed.symm.trans admitted)
  exact ⟨ag,run,alone⟩

theorem mainAfterState {x tid o} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (LegPlans.Site.transformer.back o [])) :
    (∀ i (hi : i<Reg.count), i∈([3,4,12,13,14,22,39,53] : List Nat) →
      (argsOf (ThreadContext.capture x.machine))[i]=o.values[i]) ∧
    x.machine.RIP=Cut.transformerBack.pc ∧ x.machine.external=o.store := by
  have at_ := (runningAt ag run).2
  have live : ∀ i∈([3,4,12,13,14,22,39,53] : List Nat), (i,i)∈entryMap (Img.Fn.main.live 17) := by decide +kernel
  refine ⟨?_,?_,(runningAt ag run).1.symm⟩
  · intro i hi mem
    rw [argsOf_get,Reg.ofContext_capture]
    exact (at_.at_knows i i (live i mem)).2.symm
  · obtain ⟨_,entry,pc⟩ := at_.rip
    have fn : Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
    cases Option.some.inj (fn.symm.trans entry)
    exact pc

end ProvableZdr.Llama2c.RunState.Machine
