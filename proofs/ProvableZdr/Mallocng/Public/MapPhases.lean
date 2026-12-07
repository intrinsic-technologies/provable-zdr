import ProvableZdr.Mallocng.Public.GroupEntry

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective)
open ProvableZdr.Llama2c.Musl.Mman

/-- Stores, timer expiries and a task phase change all leave the address space
and the next backing-page number unchanged. -/
structure WrapperPhase (m z : KernelData) (W : List Range) : Prop where
  frame : CallMem m z (fun _ => False) W
  space : z.currentSpace?=m.currentSpace?
  next : z.backing.nextPage=m.backing.nextPage

theorem WrapperPhase.ofStored {m z W} (st : StoredThen m z W) (inj : AllInjective m) (sys : HeapSys m)
    (wr : ∀ w∈W, Writable image.code m w.1 w.2) : WrapperPhase m z W := by
  obtain ⟨k,kb,times⟩ := st
  obtain ⟨b,store⟩ := kb.eq
  have eq := TimersExpired.memory times
  exact ⟨CallMem.of_stored ⟨k,kb,times⟩ inj sys.files (sys.space.imp fun _ h => h.1) wr _,
    eq.1.trans (store ▸ rfl),by rw [eq.2.1,kb.nextPage]⟩

theorem WrapperPhase.phase {m z t} (h : PhaseChanged m z t) (cur : m.current=some t) : WrapperPhase m z [] :=
  ⟨CallMem.of_phase h cur _ [],(h.memory cur).1,congrArg BackingStore.nextPage (h.memory cur).2⟩

theorem WrapperPhase.setPhase {m t task} (cur : m.current=some t) (found : m.task? t=some task) (ph : Task.Phase) :
    WrapperPhase m (m.setTask t {task with phase:=ph}) [] :=
  ⟨CallMem.of_setPhase cur found ph _ [],currentSpace_setTask m t _ _ cur found rfl,rfl⟩

theorem WrapperPhase.trans {m z k U W} (h : WrapperPhase m z U) (h' : WrapperPhase z k W) :
    WrapperPhase m k (U++W) :=
  ⟨(h.frame.trans h'.frame).mono (fun _ x => x.elim id id) (fun _ x => x),h'.space.trans h.space,h'.next.trans h.next⟩

theorem WrapperPhase.memory {m z W} (h : WrapperPhase m z W) : Memory.space z=Memory.space m := by
  unfold Memory.space;rw [h.space]

theorem WrapperPhase.heap {E H m z W} (h : WrapperPhase m z W) (inv : HeapInv E m H)
    (away : ∀ w∈W, ∀ f∈H.fields,NumDisjoint f.range w) : HeapInv E z H := by
  have rw {a n} (old : Readable m a n ∧ Writable E.code m a n) : Readable z a n ∧ Writable E.code z a n :=
    ⟨AM.cm_readable h.frame old.1 (by simp),AM.writable_through h.frame old.2 (by simp) (by simp)⟩
  have eq := h.memory
  obtain ⟨wf,mem,data⟩ := inv
  refine ⟨wf,⟨?_,fun r hr kind => rw (mem.rw r hr kind),rw mem.ctxRW⟩,?why⟩
  case why =>
    refine ⟨eq ▸ data.budget,?_,?_,?_,?_⟩
    · intro r hr x lo hi p off loc
      rw [eq] at loc; rw [h.frame.files.1];exact data.noFile r hr x lo hi p off loc
    · intro r hr x lo hi;rw [eq];exact data.regionsAnon r hr x lo hi
    · intro a ha; refine ⟨(data.foreignMapped a ha).1,?_⟩
      intro i hi; rw [eq];exact (data.foreignMapped a ha).2 i hi
    · intro sp hs; exact data.brk sp (h.space ▸ hs)
  intro f hf
  apply AM.cm_holds h.frame (mem.fields f hf) (by simp)
  intro i hi w hw
  have apart := away w hw f hf
  unfold NumDisjoint at apart; dsimp only [Field.range] at apart; omega

theorem WrapperPhase.facts {m z W} (h : WrapperPhase m z W) (sys : HeapSys m) (inj : AllInjective m) :
    HeapSys z ∧ AllInjective z := by
  have eq := h.memory
  obtain ⟨sp,found,ok⟩ := sys.space
  exact ⟨⟨Musl.CallsReady.of_kernelKept sys.ready h.frame.kernel,⟨sp,h.space.trans found,ok⟩,
    AM.allocated_of_view sys.allocated (fun _ => by rw [eq]) h.next h.frame.files.1,
    fun x mp p hm wr backing => by rw [eq] at hm;rw [h.frame.files.1];exact sys.files x mp p hm wr backing,
    h.frame.kernel.currentProcess ▸ sys.process⟩,inj.of_space eq⟩

end ProvableZdr.Mallocng.Malloc.Public
