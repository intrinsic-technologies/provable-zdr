import ProvableZdr.Llama2c.Musl.Stdio.ExitPublic
import ProvableZdr.Llama2c.Musl.Stdio.ExitDrainedReady

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure CleanContext extends Context where
  session : Session
  heap : Mallocng.HeapState
  phase : InputPhase

abbrev CleanContext.inv (a : CleanContext) (m : KernelData) := StdioInv a.session (FileHeap.owns a.heap) a.files a.phase m

structure CleanEntry (a : CleanContext) : Prop where
  invariant : a.inv a.caller.mem
  drained : Drained a.toContext
  enter : Entry a.caller
  apart : ∀ ptr∈externalCells a.files, ∀ i : Slot, Apart a.caller.mem ptr 8 (slot a.caller i) 8
  ret : a.caller.Returnable
  unarmed : NoArmedTimer a.caller.mem

def cleanSpec : CallsSpec true where
  Ctx := CleanContext
  pre a v m := a.caller.Holds v m ∧ CleanEntry a
  post a o rs := a.caller.Returns o ∧ rs=[] ∧ a.inv o.store ∧ Scratch a.caller o.store

theorem cleanBudget (limit : Nat) : CallsBudgetAt image "__stdio_exit" cleanSpec limit 619 := by
  intro a v m bound pre s
  obtain ⟨holds,h⟩ := pre
  have init := initialOfInv h.invariant h.apart
  have ready := readyDrained h.drained h.invariant h.enter init h.ret h.unarmed
  obtain ⟨t,ent,game⟩ := budget limit a.toContext v m bound ⟨holds,ready⟩ s
  refine ⟨t,ent,?_⟩
  intro K L tid cur alone α obs base
  apply Calls.mapEnd (game K L tid cur alone α obs base)
  rintro events u ((⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩) | ⟨_,_,no,_⟩)
  · obtain ⟨empty,scratch_⟩ := finalScratch h.drained post
    have kept := h.invariant.afterStack scratch_ h.drained.away
    exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ ⟨post.1,empty,kept,scratch_⟩ log
  · exact no.elim
  · exact no.elim

theorem cleanContract : SatisfiesCalls image "__stdio_exit" cleanSpec := fun lim => ⟨619,cleanBudget lim⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
