import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.Main
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior

structure BlockPrefix (l : Launch) (start now : List Decision) (x : State Img.image) : Prop where
  history : ∃ turns, now=start++turns ∧ OutsidePrefix l start turns
  state : atPrefix l now=x.machine
  memory : Calls.AllocatorReplies.PhysicalFacts l x.machine
  sockets : ∀ id, x.machine.external.socket? id=none
  zombies : NoExternalZombie x.machine.external
  armed : armedCount x.machine.external≤armedCount l.initial.external

theorem BlockPrefix.append {l start now x d y} (h : BlockPrefix l start now x)
    (away : publicRequest x.machine x.machine.RIP=none)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [])
    (physical : Calls.AllocatorReplies.PhysicalFacts l y.machine)
    (sockets : ∀ id, y.machine.external.socket? id=none) (zombies : NoExternalZombie y.machine.external)
    (count : armedCount y.machine.external≤armedCount x.machine.external) : BlockPrefix l start (now++[d]) y := by
  obtain ⟨ds,eqn,hist⟩ := h.history
  have state := eqn ▸ h.state
  obtain ⟨next,at_⟩ := hist.next (state.symm ▸ (step_next go).1) (state.symm ▸ away)
  exact ⟨⟨ds++[d],by rw [eqn,List.append_assoc],next⟩,by rwa [eqn,List.append_assoc],physical,sockets,zombies,Nat.le_trans count h.armed⟩

theorem BlockPrefix.start {l ds x} (ex : (Ladder.trace P l.initial ds).ending=.exhausted)
    (state : atPrefix l ds=x.machine) (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (sockets : ∀ id, x.machine.external.socket? id=none) (zombies : NoExternalZombie x.machine.external)
    (armed : armedCount x.machine.external≤armedCount l.initial.external) : BlockPrefix l ds ds x :=
  ⟨⟨[],(List.append_nil ds).symm,.start ex⟩,state,phys,sockets,zombies,armed⟩

theorem afterInstruction {l x y t u} (before : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (back : Agrees Img.instrs.lifting y)
    (go : Running y l.tid u) (keeps : BuildTokenizerSampler.BodyKeeps t.cursor.body) (step : t.step Img.image=.next u) :
    Calls.AllocatorReplies.PhysicalFacts l y.machine := by
  have m := (running_relation ag run).store
  have z := (running_relation back go).store
  have start : BuildTokenizerSampler.Files x.machine.external t.cursor.store := by rw [m]; exact ⟨before.apart,rfl,fun _ _ _ _ => rfl⟩
  have files := keeps.next start step
  rw [z] at files
  have store := thread_step_store step
  have pages := BuildTokenizerSampler.threadNextPage step
  rw [m,z] at store pages
  have sp : y.machine.external.currentSpace?=x.machine.external.currentSpace? := by rw [store]; rfl
  exact before.backing store files.2
    ⟨by simpa only [files.2.1,pages] using before.space.allocated.files,
     by simpa only [Memory.space,sp,pages] using before.space.allocated.mapped⟩ files.1

end ProvableZdr.Llama2c.RunState.Machine
