import ProvableZdr.Llama2c.Main.StartupLegs.Origins
import ProvableZdr.Llama2c.Main.StartupLegs.MainHeap
import ProvableZdr.Llama2c.Main.StartupLegs.StackFrame
import ProvableZdr.Llama2c.Main.StartupLegs.StackZero

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup
open Concrete CallLegs

theorem mainFreeFd {l : Launch} {c o rs d} (cfg : Input l.initial c) (init : Initialized l.initial c o rs)
    (main : MainInput l.initial o d) :
    ∃ t, d.mem.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none := by
  obtain ⟨task,table,found,tab,contents,_⟩ := l.ok.descriptorView
  obtain ⟨r,w,fds⟩ := l.ok.fds
  obtain ⟨p,ch,_,_,loaded⟩ := (startupLaunch l).loaded
  have current : l.initial.external.current = some l.tid := by
    obtain ⟨_,built⟩ := load_eq_build p _ _ ch l.tid loaded
    rw [built,build_current]
  refine ⟨table,(mainOrigins cfg init main).table.trans (by simp [KernelData.currentFileTable?,
    KernelData.currentTask?,current,found,tab]),?_⟩
  intro fd ge
  cases hit : table.descriptors.get? fd with
  | none => rfl
  | some desc =>
    have mem : (fd,desc) ∈ table.descriptors.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit
    rw [contents,fds] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> have val := congrArg Prod.fst h <;> cases val <;> contradiction

theorem mainShutdown {l : Launch} {c o rs d} (cfg : Input l.initial c) (init : Initialized l.initial c o rs)
    (main : MainInput l.initial o d) (space : Memory.space d.mem = Memory.space l.initial.external) :
    ExitReads d.mem := by
  have initial := (launchFacts l).shutdown
  have read {a n} (h : Readable l.initial.external a n) : Readable d.mem a n :=
    ⟨h.1,Accessible.of_space space h.2⟩
  have lock := shutdownWordPart 0x417328 0 32 (by decide) (by decide)
    (main.staticWord cfg init 0x417328 (by decide) (by decide) (by decide))
  exact ⟨⟨read initial.fini.1,(main.staticWord cfg init 0x416fa8 (by decide) (by decide) (by decide)).trans initial.fini.2⟩,
    ⟨read initial.weak.1,(main.staticWord cfg init 0x416fe0 (by decide) (by decide) (by decide)).trans initial.weak.2⟩,
    ⟨read initial.lock.1,lock.trans initial.lock.2⟩,read initial.tid,read initial.flag⟩

theorem mainAux {l : Launch} {s : KernelState} {raw} (heap :
    Llama2c.Calls.HeapHere (heapEnv l) (firstHeap l) 0x418078 [] s.external raw 32768 0)
    (cold : (firstHeap l).ctx.initDone = 0) :
    Readable s.external 0x417368 8 ∧ Auxv s (firstHeap l) (memLoad s.external 0x417368 64) := by
  obtain ⟨rd,aux,count,values,random,separate⟩ := heap.auxv cold
  refine ⟨rd,aux,count,values,random,?_⟩
  intro r hr
  apply separate r
  simp only [List.mem_cons] at hr
  rcases hr with rfl|rfl|mem
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

end ProvableZdr.Llama2c.Composition.Startup
