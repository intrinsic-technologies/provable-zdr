import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Instruction
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Point
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Cleanup

/-- The lifted cursor may have acquired timer expirations since its native
block-step proof. Its register bank and return stack stay indexed by that proof. -/
structure AtCursor (l : Launch) (row p : List Decision) (H : HeapState) (t : Thread KernelData)
    (x : State Img.image) : Prop extends Point l row p H x where
  agrees : Agrees Img.instrs.lifting x
  only : OnlyTask x.machine l.tid
  runs : ∃ actual, Running x l.tid actual ∧ Shifted t actual

private theorem readyStep {l row p H x t u} (at_ : AtCursor l row p H t x) (fn : t.fn="free_tokenizer")
    (inst : t.step Img.image=.next u) :
    ∃ actual next, Running x l.tid actual ∧ Shifted t actual ∧ actual.fn="free_tokenizer" ∧
      actual.step Img.image=.next next ∧ Shifted u next := by
  obtain ⟨actual,run,shift⟩ := at_.runs
  obtain ⟨m,hist,rfl⟩ := shift
  have loc : ExpiryLocal Img.code t.cursor.body :=
    (cursor (running_relation at_.agrees run).boundary fn).2
  have shifted : Shifted t (t.withStore m) := ⟨m,hist,rfl⟩
  obtain ⟨next,go,after_⟩ := shifted.next loc inst
  exact ⟨_,_,run,shifted,fn,go,after_⟩

private theorem instruction {l row H t u b} (closed : heapCallsClosed l row) (fn : t.fn="free_tokenizer")
    (inst : t.step Img.image=.next u)
    (resume : ∀ p x, AtCursor l row p H u x → RowSuffix l .freeTokenizer (atPrefix l row) b p x) :
    Instruction l .freeTokenizer (atPrefix l row) b (fun p x => AtCursor l row p H t x) := by
  refine ⟨fun h => h.state,fun h => h.safe,fun h => h.pipe,fun h => h.toPoint.kernel,?_,?_,?_,?_⟩
  · intro p x h
    obtain ⟨_,_,run,_,name,_,_⟩ := readyStep h fn inst
    exact (away h.state h.agrees run name).2
  · intro p x h
    obtain ⟨_,_,run,_,_,step,_⟩ := readyStep h fn inst
    exact ⟨h.agrees,h.only,_,_,run,step⟩
  · intro p x d y h idle go
    obtain ⟨actual,next,run,shift,name,step,_⟩ := readyStep h fn inst
    have outside := (away h.state h.agrees run name).1
    rcases idle with ⟨tid,rfl⟩|⟨f,a,rfl⟩
    · rcases h.agrees.lone_running Img.instrs run h.only step (.schedule tid) with bad|⟨_,sched⟩|
        ⟨_,_,bad,_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩
      · rw [go] at bad; contradiction
      · rw [go] at sched; cases sched
        exact ⟨h.toPoint.schedule closed outside go,h.agrees,h.only,h.runs⟩
      all_goals contradiction
    · rcases h.agrees.trigger_every f a with rej|⟨op,st,dl,tm,found,target,armed,fired,_⟩
      · rw [go] at rej; contradiction
      · rw [go] at fired; cases fired
        have stored := (running_relation h.agrees run).store
        have changed := shift.afterTimer tm (stored ▸ found) target armed
        rw [stored] at changed
        exact ⟨h.toPoint.expire closed outside found target armed go,h.agrees.expired ..,h.only,_,run.expired ..,changed⟩
  · intro p x i y h go
    obtain ⟨actual,next,run,_,name,step,after_⟩ := readyStep h fn inst
    rcases h.agrees.lone_running Img.instrs run h.only step (.run i) with bad|⟨bad,_⟩|
        ⟨input,z,eqn,fired,runs,ag,only,_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩|⟨_,_,bad,_⟩|⟨_,bad,_⟩
    · rw [go] at bad; contradiction
    · contradiction
    · rw [go] at fired; cases fired
      exact ⟨(ordinaryCursor (i:=i) h.agrees run name).2,resume _ _
        ⟨h.toPoint.run closed h.agrees run name step go ag runs,ag,only,_,runs,after_⟩⟩
    all_goals contradiction

def ordinaryCost (l : Launch) (n : Nat) := n*(1+armedCount l.initial.external)

/-- Execute the ordinary instructions up to the allocator or branch target.
Each completed subspan carries the exact prefix where its endpoint was reached. -/
theorem span {l row H n t u b} (closed : heapCallsClosed l row) (path : StepsN Img.image n t u)
    (names : ∀ {k v}, StepsN Img.image k t v → k<n → v.fn="free_tokenizer")
    (resume : ∀ p x, AtCursor l row p H u x → RowSuffix l .freeTokenizer (atPrefix l row) b p x) :
    ∀ p x, AtCursor l row p H t x →
      RowSuffix l .freeTokenizer (atPrefix l row) (b+ordinaryCost l n) p x := by
  induction path with
  | zero => simpa only [ordinaryCost,Nat.zero_mul,Nat.add_zero] using resume
  | @succ j t mid u step rest ih =>
    intro p x h
    have next := ih (fun pre k => names (.succ step pre) (by omega)) resume
    have full := (instruction closed (names (.zero _) (by omega)) step next).prepend h
    simpa only [ordinaryCost,Nat.succ_mul,Nat.add_assoc] using full

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
