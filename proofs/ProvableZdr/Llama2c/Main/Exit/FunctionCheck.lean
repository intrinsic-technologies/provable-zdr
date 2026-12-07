import ProvableZdr.Llama2c.Main.Exit.NativeWalk
import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem guarded_no_mem {p pre} {effect : KernelState → Effect} {reads args m value k}
    (unchanged : ∀ t : KernelState, (effect t).components.filter Component.isMem = [])
    (result : OpOn.eval code (.exec p pre effect reads) args m = some (value,k)) : NativeStore m k := by
  simp only [OpOn.eval] at result
  split at result
  · rw [external_noMem (noMem_of_filter (unchanged _)),Op.state_external_kernel] at result
    cases result
    exact .same
  · contradiction

/-- Discharge the memory footprint of each operation in a concrete basic block. -/
macro "guarded_ops" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [Guarded,and_true]
   repeat' constructor
   all_goals intro args m v k ev
   all_goals first
     | (change some (_,m) = some (v,k) at ev; cases ev; exact .same)
     | (apply guarded_no_mem _ ev; intro s; rfl)
     | (unfold pushR64Effect at ev; rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (rw [callEffect_exec_kernel] at ev; split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (rw [exec_callMem_kernel] at ev; split at ev <;> cases ev; exact .write _ _ ‹(_ ∧ _) ∧ _›.1.1)
     | (unfold movM32Imm32Effect at ev; erw [exec_storeEffect_kernel (n:=32)] at ev
        split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (unfold movM64Imm32Effect at ev; erw [exec_storeEffect_kernel (n:=64)] at ev
        split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (unfold movupsM128XmmEffect at ev; erw [exec_storeEffect_kernel (n:=128)] at ev
        split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (erw [exec_rmw_kernel (by intro s; simp only [orMImm8Effect_components]; rfl)] at ev
        simp only [orMImm8Effect,applyWrites_cons,applyWrites_nil,Write.apply_mk,Operand.write,Op.state_external_kernel] at ev
        split at ev <;> cases ev; exact .write _ _ (by assumption))
     | (erw [exec_store_kernel (by intro s; simp only [movM8Imm8Effect_components,movM64R64Effect_components,movM32R32LowEffect,storeEffect_components]; rfl)] at ev
        simp only [movM8Imm8Effect,movM64R64Effect,movM32R32LowEffect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
        split at ev <;> cases ev; exact .write _ _ (by assumption))))

structure CheckedFunction (count : Sym → Nat) (f : Sym) : Prop where
  blocks : ∀ {F b body}, image.func f = some F → F.blocks b = some body →
    0 < (F.counts b).length ∧ Targets.targets count f body = true ∧ ExpiryLocal code body ∧ Guarded body
  pc : ∀ {F b body}, image.func f = some F → F.blocks b = some body →
    ∀ t : Thread KernelData, t.fn = f → t.label = b → t.index < (F.counts b).length → OrdinaryPC t

/-- Register linked instruction addresses once per function. The block table
    and instruction-count table tie each checked instruction to its lifted PC. -/
theorem checkFunction {count f e limit} (entry : image.entry f = some e)
    (facts : ∀ {b body}, e.func.blocks b = some body → 0 < (e.func.counts b).length ∧
      e.fn.code.firsts.get b + (e.func.counts b).length ≤ limit ∧
      Targets.targets count f body = true ∧ ExpiryLocal code body ∧ Guarded body)
    (decodes : ∀ i : Fin limit, let p := e.place.pc e.fn.code i
      0x401000 ≤ p.toNat ∧ p.toNat+shutdownWidth p ≤ 0x401000+69718 ∧ shutdownDecode p = true ∧ outsideSites p = true) :
    CheckedFunction count f := by
  have lookup := Image.func_of_entry entry
  constructor
  · intro F b body found block
    cases Option.some.inj (lookup.symm.trans found)
    obtain ⟨positive,_,rest⟩ := facts block
    exact ⟨positive,rest⟩
  · intro F b body found block t fn label inside
    cases Option.some.inj (lookup.symm.trans found)
    obtain ⟨_,range,_⟩ := facts block
    let i := e.fn.code.firsts.get b + t.index
    have hi : i < limit := by dsimp [i]; omega
    obtain ⟨lo,stop,decode,away⟩ := decodes ⟨i,hi⟩
    refine ⟨e.place.pc e.fn.code i,?_,lo,stop,decode,.inl away⟩
    change (image.entry t.fn).map _ = _
    rw [fn,entry,label]
    rfl

def regionOfFunctions {count} (checked : ∀ f, 0 < count f → CheckedFunction count f) : NativeRegion :=
  ⟨count,fun member => (checked _ member).blocks,fun member => (checked _ member).pc⟩

end ProvableZdr.Llama2c.Main.Exit
