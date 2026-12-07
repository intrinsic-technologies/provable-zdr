import ProvableZdr.Llama2c.Musl.Stdio.VfprintfFlagsInv
import ProvableZdr.Llama2c.Musl.Stdio.PrintBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A variadic wrapper changes only its stack when constructing the va_list.
Its own epilogue returns in the formatter's final memory. -/
theorem Print.preserve {body : CallsSpec true} {a : Print.Context body} {x o rs s H fs phase}
    (out : (Print.wrap x body).post a o rs) (inv : StdioInv s (FileHeap.owns H) fs phase a.caller.mem)
    (away : StackApart a.caller.mem fs (Print.writes a.caller x))
    (run : StdioInv s (FileHeap.owns H) fs phase a.inner.mem → ∀ mid, body.post a.formatter mid rs →
      StdioInv s (FileHeap.owns H) fs phase mid.store) : StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,mid,real,post,_,store⟩ := out
  have entry := inv.afterStack (Print.frame a.caller x) away
  rw [←real.child.memory] at entry
  rw [store]; exact run entry mid post

namespace Vfprintf

/-- Only the effects of the two formatter children are supplied by B2.
The wrapper handles orientation, flag changes and all its own stack stores. -/
structure FormatInv {dry body} (a : FormatContext dry body) (first : Bool) (s : Session) (H : Mallocng.HeapState)
    (fs : List OpenFileSlot) (phase : InputPhase) : Prop where
  stream : Vfprintf.stream a.caller=stdout ∨ Vfprintf.stream a.caller=stderr
  stack : StackApart a.caller.mem fs (dryWrites a.caller)
  inspect : ∀ d checked, CoreChild a.caller d 0 → d.mem=dryMem a.caller → Arrived a.caller d 2 dryPC → dry.post (a.inspect d) checked →
    StdioInv s (FileHeap.owns H) fs phase d.mem → StdioInv s (FileHeap.owns H) fs phase checked.store ∧ BufferGeometry a.caller fs checked.store first
  render : ∀ actual, AtRender a actual first → StdioInv s (FileHeap.owns H) fs phase actual.mem → ∀ mid rs, body.post (a.render actual) mid rs →
    StdioInv s (FileHeap.owns H) fs phase mid.store ∧ FileAccess mid.store (Vfprintf.stream a.caller) ∧
      OutputRetained mid.store (Vfprintf.stream a.caller) fs [(Vfprintf.stream a.caller,4)]

theorem bufferedPreserves {first dry B body} {a : FormatContext dry body} {o rs s H fs phase}
    (out : (bufferedSpec B body first).post a o rs) (inv : StdioInv s (FileHeap.owns H) fs phase a.caller.mem)
    (h : FormatInv a first s H fs phase) : StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,d,checked,actual,mid,child,dm,parsed,core,mem,post,bp,go,store,saved,_,_,dryRun⟩ := out
  have before := inv.afterStack (dryFrame a.caller) h.stack
  obtain ⟨next,g⟩ := h.inspect d checked child dm dryRun parsed (dm ▸ before)
  have active := renderInvariant next h.stream g
  have arrived : AtRender a actual first := ⟨d,checked,child,dm,parsed,core,bp,mem,go⟩
  obtain ⟨after_,file,away⟩ := h.render actual arrived (mem ▸ active) mid rs post
  rw [store]; exact restoreInvariant after_ file h.stream away saved

end Vfprintf
end ProvableZdr.Llama2c.Musl.Stdio
