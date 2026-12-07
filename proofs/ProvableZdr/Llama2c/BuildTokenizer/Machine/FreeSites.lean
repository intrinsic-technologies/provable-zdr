import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Inline
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeReady

/-! The physical return of each free inside `free_tokenizer`, after A's
annotated allocator bridge. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM Mallocng
open Composition Composition.Concrete Composition.CallLegs Spec Llama2c.BuildTokenizer.Free

set_option maxRecDepth 16000

/-- After each of the three inner calls the physical register file shows the
popped stack pointer, and RIP is the pushed guard. -/
theorem callerRegistersAt {tid : Tid} (a : Free.Site) {y : LinuxUserProofs.VM.State Img.image}
    {out : CFG.Output Value KernelData Reg.count} {s : Frames}
    (ag : Agrees Img.instrs.lifting y)
    (run : Running y tid (block (a.label+1) a.after out.values out.store s)) :
    word out.values 4 = reg y.machine .rsp ∧ (Machine.ThreadContext.capture y.machine).RIP = a.guard := by
  have atThread : Llama2c.Main.BuildTokenizerSampler.AtThread tid y _ := ⟨ag, run⟩
  have rel := atThread.relation
  have rsp := (rel.boundary.at_knows 4 4 (by
    cases a
    case piece => change (4,4) ∈ entryMap (Img.Fn.free_tokenizer.live 3); decide +kernel
    case vocab => change (4,4) ∈ entryMap (Img.Fn.free_tokenizer.live 5); decide +kernel
    case scores => change (4,4) ∈ entryMap (Img.Fn.free_tokenizer.live 6); decide +kernel)).2
  obtain ⟨entry, found, rip⟩ := rel.boundary.rip
  have fn : Img.image.entry "free_tokenizer" =
      some ⟨Img.Fn.free_tokenizer.fn, Img.place_free_tokenizer⟩ :=
    Image.ofList_entry (code := Img.code) Img.namesNodup
      (e := ⟨Img.Fn.free_tokenizer.fn, Img.place_free_tokenizer⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "free_tokenizer")) rfl
  change Img.image.entry "free_tokenizer" = _ at found
  cases Option.some.inj (found.symm.trans fn)
  refine ⟨congrArg (Value.get 64) rsp, ?_⟩
  cases a <;> exact rip

theorem callerRegisters {l : Launch} (a : Free.Site) {y : LinuxUserProofs.VM.State Img.image}
    {out : CFG.Output Value KernelData Reg.count} {s : Frames}
    (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (block (a.label+1) a.after out.values out.store s)) :
    word out.values 4 = reg y.machine .rsp ∧ (Machine.ThreadContext.capture y.machine).RIP = a.guard :=
  callerRegistersAt a ag run

end ProvableZdr.Llama2c.BuildTokenizer.Machine
