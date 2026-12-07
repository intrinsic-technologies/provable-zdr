import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM

/-- Static evidence from the linked image; the block label need not be the function's entry. -/
def BlockAt (img : Image KernelData) (f : Sym) (b : Nat) (pc : BitVec 64) : Prop :=
  ∃ F body, img.func f = some F ∧ F.blocks b = some body ∧ img.blockAddr f b = some pc

/-- The VM admission shared by instruction legs and call legs. Its concrete machine is
    definitionally the reached state, and its lifted registers and store come from that state. -/
theorem enterAt {l : Launch} {c : Cut} {s : KernelState} (here : Here Concrete.carry l c s)
    {img : Image KernelData} (G : Image.Instrs engineMachine img) (linked : img.code = Llama2c.Img.code)
    {f : Sym} {b : Nat} (block : BlockAt img f b c.pc) (stack : List (Frame KernelData))
    (accepted : G.lifting.StackOk f stack) (signals : SignalsOk G.lifting stack) :
    ∃ th, Thread.enter img f b (argsOf (ThreadContext.capture s)) s.external stack = some th ∧
      Agrees G.lifting (launchThread img s l.tid (some th)) ∧
      Running (launchThread img s l.tid (some th)) l.tid th ∧ OnlyTask s l.tid := by
  obtain ⟨F, body, func, hb, pc⟩ := block
  obtain ⟨task, found, user⟩ := here.1.1.user
  have entered := Thread.enter_of_blocks func hb (argsOf (ThreadContext.capture s)) s.external stack
  have agree := here.2.1.reentry.enterAt G linked here.1.1.current found user
    (pc.trans (congrArg some here.1.1.rip.symm)) accepted signals entered
  exact ⟨_, entered, agree.1, agree.2, here.2.1.onlyTask⟩

/-- A leg that stops before returning to its outer caller can start over the empty frame stack. -/
theorem enterAtNil {l : Launch} {c : Cut} {s : KernelState} (here : Here Concrete.carry l c s)
    {img : Image KernelData} (G : Image.Instrs engineMachine img) (linked : img.code = Llama2c.Img.code)
    {f : Sym} {b : Nat} (block : BlockAt img f b c.pc) :
    ∃ th, Thread.enter img f b (argsOf (ThreadContext.capture s)) s.external [] = some th ∧
      Agrees G.lifting (launchThread img s l.tid (some th)) ∧
      Running (launchThread img s l.tid (some th)) l.tid th ∧ OnlyTask s l.tid := by
  obtain ⟨F, body, func, hb, pc⟩ := block
  obtain ⟨entry, found, _⟩ := Image.func_eq_some func
  exact enterAt here G linked ⟨F, body, func, hb, pc⟩ []
    ⟨entry, found, stackOk_nil _⟩ (fun _ member => nomatch member)

end ProvableZdr.Llama2c.Composition.CallLegs
