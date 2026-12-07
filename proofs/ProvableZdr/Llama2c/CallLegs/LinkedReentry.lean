import ProvableZdr.Llama2c.CallLegs.Reentry
import ProvableZdr.Llama2c.CallLegs.CutBlock

namespace ProvableZdr.Llama2c.Composition

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM CallLegs

private theorem linkedAtIndex (i : Nat) (hi : i < Llama2c.Img.entries.length) (b : Nat) (pc : BitVec 64)
    (body : (Llama2c.Img.entries[i].func.blocks b).isSome = true)
    (addr : Llama2c.Img.entries[i].place.blockAddr Llama2c.Img.entries[i].fn.code b = pc) :
    BlockAt Llama2c.Img.image Llama2c.Img.entries[i].fn.name b pc := by
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp body
  have listed := List.getElem?_eq_getElem hi
  exact ⟨_, body, Image.ofList_func Llama2c.Img.namesNodup listed, found,
    (Image.ofList_blockAddr Llama2c.Img.namesNodup listed b).trans (congrArg some addr)⟩

set_option maxRecDepth 18000 in
theorem Cut.linkedBlock (c : Cut) : BlockAt Llama2c.Img.image c.block.1 c.block.2 c.pc := by
  cases c with
  | elf => exact linkedAtIndex 3 (by decide) 0 _ rfl rfl
  | main => exact linkedAtIndex 2 (by decide) 0 _ rfl rfl
  | parsed => exact linkedAtIndex 2 (by decide) 12 _ rfl rfl
  | checkpoint => exact linkedAtIndex 15 (by decide) 0 _ rfl rfl
  | weights => exact linkedAtIndex 14 (by decide) 0 _ rfl rfl
  | weightsBack => exact linkedAtIndex 15 (by decide) 22 _ rfl rfl
  | checkpointBack => exact linkedAtIndex 16 (by decide) 1 _ rfl rfl
  | state => exact linkedAtIndex 11 (by decide) 0 _ rfl rfl
  | transformerBack => exact linkedAtIndex 2 (by decide) 17 _ rfl rfl
  | tokenizer => exact linkedAtIndex 20 (by decide) 0 _ rfl rfl
  | tokenizerBack => exact linkedAtIndex 2 (by decide) 20 _ rfl rfl
  | sampler => exact linkedAtIndex 40 (by decide) 0 _ rfl rfl
  | samplerBack => exact linkedAtIndex 2 (by decide) 21 _ rfl rfl
  | chat => exact linkedAtIndex 27 (by decide) 0 _ rfl rfl
  | chatBack => exact linkedAtIndex 2 (by decide) 26 _ rfl rfl
  | freeSampler => exact linkedAtIndex 39 (by decide) 0 _ rfl rfl
  | samplerFreed => exact linkedAtIndex 2 (by decide) 28 _ rfl rfl
  | freeTokenizer => exact linkedAtIndex 21 (by decide) 0 _ rfl rfl
  | tokenizerFreed => exact linkedAtIndex 2 (by decide) 29 _ rfl rfl
  | freeTransformer => exact linkedAtIndex 17 (by decide) 0 _ rfl rfl
  | transformerFreed => exact linkedAtIndex 2 (by decide) 30 _ rfl rfl
  | mainBack => exact linkedAtIndex 32 (by decide) 2 _ rfl rfl
  | exit => exact linkedAtIndex 1 (by decide) 0 _ rfl rfl

/-- At all 23 cuts the row starts with an agreeing, running VM over any accepted caller stack. -/
theorem enterCut {l : Launch} {c : Cut} {s : KernelState} (here : Here Concrete.carry l c s)
    (G : Image.Instrs engineMachine Llama2c.Img.image) (stack : List (Frame KernelData))
    (accepted : G.lifting.StackOk c.block.1 stack) (signals : SignalsOk G.lifting stack) :
    ∃ th, Thread.enter Llama2c.Img.image c.block.1 c.block.2 (argsOf (ThreadContext.capture s))
        s.external stack = some th ∧
      Agrees G.lifting (launchThread Llama2c.Img.image s l.tid (some th)) ∧
      Running (launchThread Llama2c.Img.image s l.tid (some th)) l.tid th ∧ OnlyTask s l.tid :=
  CallLegs.enterAt here G rfl c.linkedBlock stack accepted signals

/-- Re-entry at a main cut, including mid-function continuations, with no outer lifted frames. -/
theorem enterCutNil {l : Launch} {c : Cut} {s : KernelState} (here : Here Concrete.carry l c s)
    (G : Image.Instrs engineMachine Llama2c.Img.image) :
    ∃ th, Thread.enter Llama2c.Img.image c.block.1 c.block.2 (argsOf (ThreadContext.capture s))
        s.external [] = some th ∧
      Agrees G.lifting (launchThread Llama2c.Img.image s l.tid (some th)) ∧
      Running (launchThread Llama2c.Img.image s l.tid (some th)) l.tid th ∧ OnlyTask s l.tid :=
  CallLegs.enterAtNil here G rfl c.linkedBlock

end ProvableZdr.Llama2c.Composition
