import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng ScratchDepth.Interior Img

/-- A timer-shifted entry is the very same malloc activation on the
    current physical store, with its full caller stack. -/
theorem shiftedMallocEntry {l : Launch} {w m stack source u x}
    (entered : Thread.enterFn image "malloc" w m stack = some source)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (shift : Shifted source u) :
    TimersExpired m x.machine.external ∧ Thread.enterFn image "malloc" w x.machine.external stack = some u := by
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  rw [Thread.enterFn_of_func fn] at entered ⊢
  cases entered
  obtain ⟨k,times,rfl⟩ := shift
  have store : k = x.machine.external := (running_relation ag run).store
  exact ⟨store ▸ times,store ▸ rfl⟩

/-- At the public wrapper, the native precondition and the reached
    thread identify the physical RDI, RSP, and the word loaded at RSP. -/
theorem tableEntryRegisters {c w stack x t l ds guard}
    (pre : (mallocSpec replyRule).pre c w x.machine.external)
    (entered : Thread.enterFn image "malloc" w x.machine.external stack = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (state : atPrefix l ds = x.machine)
    (saved : c.call.ret = guard) (top : c.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit) :
    AtPC l (atPrefix l ds) 0x40639d ∧ word c.call.args 7 = reg x.machine .rdi ∧
      c.call.rsp = reg (atPrefix l ds) .rsp ∧ Composition.Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 guard.toNat := by
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  rw [Thread.enterFn_of_func fn] at entered
  cases entered
  obtain ⟨rfl,mem⟩ := pre.1.holds
  have rel := running_relation ag run
  obtain ⟨e,found,pc⟩ := rel.boundary.rip
  have link : image.entry "malloc" = some ⟨Fn.malloc.fn,place_malloc⟩ := rfl
  change image.entry "malloc" = some e at found
  cases Option.some.inj (found.symm.trans link)
  have sp : c.call.rsp = reg x.machine .rsp := congrArg (Value.get 64)
    (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2
  have size : word c.call.args 7 = reg x.machine .rdi := congrArg (Value.get 64)
    (rel.boundary.at_knows 7 7 (by change (7,7) ∈ entryMap (Fn.malloc.live 0); decide +kernel)).2
  have read : Readable x.machine.external c.call.rsp 8 := mem ▸ pre.1.ret.1
  have loaded : memLoad x.machine.external c.call.rsp 64 = guard := mem ▸ saved
  rw [state]
  exact ⟨⟨⟨ds,ex,state⟩,run.current,run.user,pc⟩,size,sp,
    sp ▸ Llama2c.Main.BuildTokenizerSampler.wordOfLoad read (by decide) top loaded⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
