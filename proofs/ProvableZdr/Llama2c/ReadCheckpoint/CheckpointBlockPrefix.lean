import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointPhysicalPrefix

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img

variable {l : Launch} {F : CallerFrame l instrs (Here carry l .weights)} {base : List Decision} {outer : List (Frame KernelData)}

theorem Prefix.run {now x t u} (h : Prefix l F base outer now x) (running : Running x l.tid t)
    (active : frontier t.fn t.label = false) (next : t.step image = .next u) (i : StepInputs) :
    ∃ y, (linuxUserVM image instrs.knows).step x (.run i) = .next y [] ∧
      Prefix l F base outer (now ++ [.run i]) y ∧ Running y l.tid u := by
  have rel := running_relation h.agrees running
  have scope := readerGraph.next (h.place.running running) rel.boundary active next
  obtain ⟨y,go,run,agree⟩ := instrs.run_step next h.agrees running i
  have stores := thread_step_store next
  rw [rel.store,(running_relation agree run).store] at stores
  have one : OnlyTask y.machine l.tid := fun i task hit => h.only i task (by rw [stores] at hit; exact hit)
  have before : ¬ AtFrontier l x := by
    rintro ⟨t',r,at_⟩
    obtain rfl := r.thread_eq running
    simp [active] at at_
  exact ⟨y,go,h.advance before go agree one (.user run scope),run⟩

/-- Replay the remaining instructions of a block on the same physical prefix.
    Only its source must precede the frontier. Its final edge may enter the mapper. -/
theorem Prefix.block {now x t u fn} (h : Prefix l F base outer now x) (run : Running x l.tid t)
    (active : frontier t.fn t.label = false) (found : image.func t.fn = some fn)
    (go : t.blockStep image = .next u) :
    ∃ turns y, (∀ d ∈ turns, d = Decision.run {}) ∧ turns.length = max 1 ((fn.counts t.label).length - t.index) ∧
      Prefix l F base outer (now ++ turns) y ∧ Running y l.tid u := by
  generalize hm : (fn.counts t.label).length - t.index = m
  induction m generalizing now x t with
  | zero =>
    have last : ¬ t.index + 1 < (fn.counts t.label).length := by omega
    obtain ⟨y,_,after,r⟩ := h.run run active (by rwa [Thread.step_last found last,←Thread.blockStep_of_func found]) {}
    exact ⟨[_],y,by simp,rfl,after,r⟩
  | succ m ih =>
    by_cases inside : t.index + 1 < (fn.counts t.label).length
    · have step := Thread.step_inside found inside
      cases adv : t.cursor.advance (dialect image.code) (fn.counts t.label)[t.index] with
      | none =>
        rw [Thread.blockStep_of_func found,Cursor.finish_of_advance_none adv] at go; cases go
      | some c =>
        rw [adv] at step
        let v := {t with index := t.index + 1,cursor := c}
        have blockStep : v.blockStep image = .next u := by
          rw [Thread.blockStep_of_func (t:=v) found]
          change Thread.transfer image t.fn t.label t.stack (c.finish (dialect image.code)) = _
          rw [Cursor.finish_of_advance adv,←Thread.blockStep_of_func found]
          exact go
        obtain ⟨y,_,atY,r⟩ := h.run run active step {}
        obtain ⟨tail,z,runs,len,atZ,runZ⟩ := ih atY r active found blockStep
          (by change (fn.counts t.label).length - (t.index + 1) = m; omega)
        refine ⟨.run {} :: tail,z,?_,by simp only [List.length_cons]; omega,?_,runZ⟩
        · intro d mem; rcases List.mem_cons.mp mem with eqn|later
          · exact eqn
          · exact runs d later
        simpa only [List.append_assoc,List.singleton_append] using atZ
    · obtain ⟨y,_,after,r⟩ := h.run run active (by rwa [Thread.step_last found inside,←Thread.blockStep_of_func found]) {}
      exact ⟨[_],y,by simp,by simp; omega,after,r⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
