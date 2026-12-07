import ProvableZdr.Llama2c.MapWeights.EmbeddingExpiry

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Mallocng.ScratchDepth.Interior

/-- The represented null store remains a fatal store on each actual thread
    obtained by expiring timers before the instruction executes. -/
structure StoreCursor (l : Launch) (u : Thread KernelData) : Prop where
  name : u.fn = "memory_map_weights"
  cert : ∀ {t}, Shifted u t → Nonempty (StoreFaultThread Img.instrs.knows Img.image l.tid t)

theorem StoreCursor.shifted {l u t} (h : StoreCursor l u) (hist : Shifted u t) : StoreCursor l t := by
  obtain ⟨k,pre,rfl⟩ := hist
  refine ⟨h.name,?_⟩
  rintro actual ⟨out,times,rfl⟩
  have append {a b c : KernelData} (first : TimersExpired a b) (last : TimersExpired b c) : TimersExpired a c := by
    induction first with
    | refl => exact last
    | expire tm found target armed _ ih => exact .expire tm found target armed (ih last)
  exact h.cert ⟨out,append pre times,rfl⟩

theorem Stuck.storeCursor {a s m u l} (h : Stuck a s m u)
    (body : ExpiryLocal Img.image.code u.cursor.body)
    (task : CallsTaskEntry u.cursor.store l.tid) (fatal : Fatal u.cursor.store l.tid) :
    StoreCursor l u := by
  refine ⟨h.name,?_⟩
  rintro _ ⟨k,times,rfl⟩
  have rest := timers_rest times
  have space := congrArg Memory.space rest
  change Memory.space k = Memory.space u.cursor.store at space
  have tasks := congrArg KernelData.tasks rest
  have procs := congrArg KernelData.processes rest
  have notifying := congrArg KernelData.notifyingChild rest
  have sockets := congrArg KernelData.sockets rest
  have current := congrArg KernelData.current rest
  have fatal' : Fatal k l.tid := ⟨fatal.staged.of_same tasks procs notifying sockets,space.symm ▸ fatal.low⟩
  exact a.faultThread h.pc h.operands (space.symm ▸ h.page)
    (stuckInsideExpiry u (h.name ▸ lookup) h.inside body h.step times)
    (task.of_tasks current tasks) fatal'

end ProvableZdr.Llama2c.MapWeights
