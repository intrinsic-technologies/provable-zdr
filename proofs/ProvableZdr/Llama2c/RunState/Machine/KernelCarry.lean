import ProvableZdr.Llama2c.RunState.Machine.Timers
import ProvableZdr.Llama2c.RunState.Constructor.Walk
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Mallocng.AllocMeta.CallMem

namespace ProvableZdr.Llama2c.RunState.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Composition.Concrete
open Constructor Llama2c.Main

private theorem kernelStores {l} {s : KernelState} {m n writes}
    (old : KernelFacts l {s with external:=m}) (edit : KeptBytes m n writes) :
    KernelFacts l {s with external:=n} := by
  apply BuildTokenizerSampler.kernelOnMain old _ edit.nextPage
  obtain ⟨back,rfl⟩ := edit.eq
  rfl

theorem kernelAtField {l p v m J g k} {s : KernelState}
    (initial : KernelFacts l {s with external:=p.call.mem}) (env : p.env=heapEnv l)
    (current : p.call.mem.current=some l.tid) (seen : Reached p k v m J g) :
    KernelFacts l {s with external:=m} := by
  induction seen with
  | start =>
    exact kernelStores initial (StackWords.save_kept p.call (savedWords p.call) p.call.mem)
  | @returned v w m H g f prev site args pre o rs J trace post kept allocs access ih =>
    have spills := f.pushFrame v m
    have start := kernelStores ih spills
    obtain ⟨oldBacking,saveEq⟩ := (StackWords.save_kept p.call (savedWords p.call) p.call.mem).eq
    have root : (saved p.call).current=some l.tid := by unfold saved;rw [saveEq];exact current
    have cur := (currentOnPath site.kernel).trans root
    have now : (f.pushed v m).current=some l.tid := by
      obtain ⟨_,eqn⟩ := spills.eq
      rw [eqn]
      exact cur
    exact Cleanup.kernelAfterHeap start now pre.1.inv.1 env rfl rfl post


private theorem heapSysAfterTimers {a b} (times : TimersExpired a b) (sys : HeapSys a) :
    HeapSys b ∧ Memory.space b = Memory.space a := by
  induction times with
  | refl => exact ⟨sys,rfl⟩
  | @expire k k' file timer st dl tm found kind armed rest ih =>
    exact ih ⟨⟨currentQuiet_expiredKernel sys.ready.quiet file st dl tm,
      noKvm_expiredKernel sys.ready.kvm file st dl tm,sys.ready.noHandler⟩,sys.space,
      ⟨sys.allocated.files,sys.allocated.mapped⟩,sys.files,sys.process⟩

/-- The final guard writes the value-cache pointer. Expiries during its
    epilogue leave all kernel fields at the physical return established. -/
theorem kernelAfterGuard {l p v m J g} {t : KernelState}
    (start : KernelFacts l {t with external:=p.call.mem}) (env : p.env=heapEnv l)
    (current : p.call.mem.current=some l.tid) (seen : Reached p 17 v m J g)
    (memory : MemoryAt p J (Guard.finalStore v m))
    (history : TimersExpired (Guard.finalStore v m) t.external) : KernelFacts l t := by
  have atGuard := kernelAtField start env current seen
  let last := Guard.finalStore v m
  have old : KernelFacts l {t with external:=last} :=
    kernelStores atGuard (KeptBytes.store m (word v 3+120) (word v 0))
  obtain ⟨space,selected,_⟩ := memory.here.sys.space
  have kept : KernelKept last t.external := (KernelKept.refl_of_space ⟨space,selected⟩).timers history
  obtain ⟨sys,same⟩ := heapSysAfterTimers history memory.here.sys
  have capture := StackWords.save_kept p.call (savedWords p.call) p.call.mem
  obtain ⟨_,stack⟩ := capture.eq
  have initial : (saved p.call).current=some l.tid := by unfold saved;rw [stack];exact current
  have cur : last.current=some l.tid := (currentOnPath memory.kernel).trans initial
  exact Cleanup.kernelAfterKept old cur kept sys (same ▸ old.low)

end ProvableZdr.Llama2c.RunState.Machine
