import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Files

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img
open Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

structure MapperEntry (s : KernelState) (c : Call) : Prop where
  rip : s.RIP = Cut.weights.pc
  rsp : word c.args 4 = reg s .rsp
  rdi : word c.args 7 = reg s .rdi
  rsi : word c.args 6 = reg s .rsi
  rdx : word c.args 2 = reg s .rdx
  rcx : word c.args 1 = reg s .rcx

theorem entry {x : State image} {tid t} {c : Call} {stack}
    (enter : Thread.enterFn image "memory_map_weights" c.args c.mem stack = some t)
    (ag : Agrees instrs.lifting x) (run : Running x tid t) : MapperEntry x.machine c := by
  rw [Thread.enterFn_of_func ProvableZdr.Llama2c.MapWeights.lookup] at enter
  cases enter
  have rel := (running_relation ag run).boundary
  constructor
  · obtain ⟨e,found,rip⟩ := rel.rip
    change image.entry "memory_map_weights" = some e at found
    have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
    cases Option.some.inj (found.symm.trans linked)
    exact rip
  · exact congrArg (Value.get 64) (rel.at_knows 4 4 (by change (4,4) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.at_knows 7 7 (by change (7,7) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.at_knows 6 6 (by change (6,6) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.at_knows 2 2 (by change (2,2) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.at_knows 1 1 (by change (1,1) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2

theorem boundary {l ds0 H0 ds H} {x : State image} {t c}
    (frame : ReaderFrame l ds0 H0 .mapped ds x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (e : MapperEntry x.machine c)
    (ret : Word x.machine (reg x.machine .rsp) 8 0x4020d8)
    (heap : HeapAt l ds H) (budget : BudgetAt l .weights H) (warm : H.ctx.initDone ≠ 0)
    (stdio : Concrete.StdioInv l x.machine H)
    (saved : Saved l .weights ds) (extra : CutExtra .weights l ds H x.machine)
    (reads : CallLegs.ExitReads x.machine.external)
    (tid : memLoad x.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val) :
    Here Concrete.carry l .weights x.machine ∧ SiteBoundary l .weights ds := by
  have cut : CutState l .weights ds H :=
    ⟨frame.cut0.launch, heap, frame.outside, budget, frame.at_ ▸ stdio,
      frame.at_ ▸ frame.kernel, frame.at_ ▸ Reentry.ofRunning instrs rfl ag run .weights e.rip,
      saved, frame.at_ ▸ reads, fun _ => frame.at_ ▸ tid, fun _ z => (warm z).elim,
      frame.at_ ▸ extra⟩
  have here : Here Concrete.carry l .weights x.machine :=
    ⟨⟨⟨⟨ds,frame.ex,frame.at_⟩,run.current,run.user,e.rip⟩,ret,frame.physical.1⟩,
     ⟨ds,H,frame.ex,frame.at_,cut⟩,frame.physical.2,stdio.budget⟩
  exact ⟨here,frame.at_ ▸ here,H,cut⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
