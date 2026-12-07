import ProvableZdr.Llama2c.Main.Exit.InputWalk

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Musl.Stdio Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

theorem ShutdownWalk.endpoint {finish n t} (walk : ShutdownWalk finish n t) :
    ∃ u, finish u ∧ Span n t u := by
  induction walk with
  | stop yes => exact ⟨_,yes,Span.refl _⟩
  | move pc local_ go mem _ ih =>
    obtain ⟨u,yes,j,le,tail⟩ := ih
    exact ⟨u,yes,j+1,by omega,.move pc local_ go mem tail⟩

/-- One counted physical span from exit's entry through both hooks, the list
    lock, and the call to close_file(stdin), in the original return frames. -/
theorem inputPrefix {l : Launch} {s c} (here : Here Concrete.carry l .exit s)
    (admission : HookAdmission s c) (entry : Exit.Entry c) :
    ∃ parent v inner u, StaticStart c parent ∧ Musl.Stdio.Exit.Live parent v ∧
      Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner ∧ Cleanup.StdinClose.Entry inner ∧
      Thread.enterFn image "close_file" inner.args inner.mem (Musl.Stdio.Exit.frame 6 0x411b3e::stdioFrames []) = some u ∧
      Span 75 (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem []) u := by
  obtain ⟨t,⟨w,m,rfl,hook⟩,front⟩ := (beforeFini (admission.mem.symm ▸ EntryWords.atCut here) entry admission.slots).endpoint
  let done_ := fun u => ∃ z k, u = exitAt 9 (Fn.exit.b9 place_exit) z k [] ∧ HookRegisters c z k
  obtain ⟨n,limit,walk⟩ := FiniRegion.walk (endAt:=done_) (k:=0) admission.geometry admission.slots hook []
    (fun z u held => .stop ⟨z,u,rfl,held⟩)
  obtain ⟨_,⟨z,k,rfl,held⟩,mid⟩ := walk.endpoint
  obtain ⟨ds,H,_,eq,cut⟩ := here.2.1
  have inv : Concrete.StdioInv l s H := eq ▸ cut.files
  obtain ⟨parent,v,inner,u,start,live,child,pre,enter,last_⟩ := openStaticWalk inv admission.mem.symm
    admission.geometry admission.slots admission.apart (errnoAtCut here admission).1.injective held []
  exact ⟨parent,v,inner,u,start,live,child,pre,enter,((front.trans mid).trans last_).mono (by omega)⟩

end ProvableZdr.Llama2c.Main.Exit
